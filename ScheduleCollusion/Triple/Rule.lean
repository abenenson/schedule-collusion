module

public import ScheduleCollusion.Triple.Counts
import Mathlib.Tactic.FieldSimp

/-!
# Lotteries from loss counts

Pay the sole source the full budget. At two sources pay each n − 4
units, the unique high player zero, and each remaining player one.
At more sources give each low player an equal share.
-/

@[expose] public section

noncomputable section
namespace ScheduleCollusion.Triple

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {c : G.ConnectedComponent} {S : Finset V} {f g : V → ℕ}

/-- Indicator of an unbeaten record. -/
def win (a : ℕ) : ℕ := if a = 0 then 1 else 0

/-- Indicator of at most one loss. -/
def mild (a : ℕ) : ℕ := if a ≤ 1 then 1 else 0

/-- Source count within S. -/
def wins (f : V → ℕ) (S : Finset V) := ∑ i ∈ S, win (f i)

/-- Count of low records within S. -/
def lows (f : V → ℕ) (S : Finset V) := ∑ i ∈ S, mild (f i)

omit [Fintype V] in
theorem tally (f : V → ℕ) (S : Finset V) :
    Tally S.card (∑ i ∈ S, f i) (wins f S) (lows f S) := by
  induction S using Finset.induction_on with
  | empty => constructor <;> simp [wins, lows]
  | @insert i S hi ih =>
    obtain ⟨ha, hb, hc, hd⟩ := ih
    have step : Tally 1 (f i) (win (f i)) (mild (f i)) := by
      unfold win mild
      split_ifs <;> constructor <;> omega
    obtain ⟨hj, hk, hl, hm⟩ := step
    unfold wins lows at *
    rw [card_insert_of_notMem hi, sum_insert hi, sum_insert hi, sum_insert hi]
    constructor <;> omega

theorem whole (ht : c.toSimpleGraph.IsTree) (T : Outcome G) :
    Tally (Fintype.card V) (Fintype.card V - 1)
      (wins (loss c T) univ) (lows (loss c T) univ) := by
  have h := tally (loss c T) univ
  rw [card_univ, show ∑ i, loss c T i = Fintype.card V - 1 by
    have := loss_sum ht T
    omega] at h
  exact h

/-- The payment in units, before division by the budget. -/
def pay (f : V → ℕ) (i : V) : ℝ :=
  units (Fintype.card V) (wins f univ) (lows f univ) (win (f i)) (mild (f i))

theorem sum_pay (f : V → ℕ) (S : Finset V) :
    ∑ i ∈ S, pay f i =
      units (Fintype.card V) (wins f univ) (lows f univ) (wins f S) (lows f S) := by
  induction S using Finset.induction_on with
  | empty => simp [units, wins, lows]
  | @insert i S hi ih =>
    rw [sum_insert hi, ih, show wins f (insert i S) = win (f i) + wins f S from sum_insert hi,
      show lows f (insert i S) = mild (f i) + lows f S from sum_insert hi]
    simp only [pay, units, Nat.cast_add]
    split_ifs <;> ring

private theorem pay_nonneg (hn : 5 ≤ Fintype.card V) (f : V → ℕ) (i : V) :
    0 ≤ pay f i := by
  have h : (5 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have := budget_pos hn
  have h' := sub_nonneg.mpr h
  unfold pay units
  split_ifs <;> positivity

private theorem pay_total (ht : c.toSimpleGraph.IsTree) (T : Outcome G) :
    ∑ i, pay (loss c T) i = budget (Fintype.card V) := by
  rw [sum_pay, units]
  obtain ⟨hs, hl, he, hw⟩ := whole ht T
  have := loss_sum ht T
  split
  · rename_i h
    rw [h, Nat.cast_one, mul_one]
  split
  · rename_i h
    have eq : (lows (loss c T) univ : ℝ) + 1 = Fintype.card V := by
      exact_mod_cast (show lows (loss c T) univ + 1 = Fintype.card V by omega)
    rw [h, Nat.cast_ofNat, budget]
    linarith
  have hp : (0 : ℝ) < lows (loss c T) univ := by
    exact_mod_cast (show 0 < lows (loss c T) univ by omega)
  exact mul_div_cancel_right₀ _ hp.ne'

/-- The rule on the full field. Players outside the tree enter with one loss. -/
def lottery (ht : c.toSimpleGraph.IsTree) (hn : 5 ≤ Fintype.card V) : Rule G where
  p T i := pay (loss c T) i / budget (Fintype.card V)
  nonneg := by
    exact fun _ _ ↦ div_nonneg (pay_nonneg hn _ _) (budget_pos hn).le
  sum_one := by
    intro T
    rw [← sum_div, pay_total ht, div_self (budget_pos hn).ne']

theorem consistent (ht : c.toSimpleGraph.IsTree) (hn : 5 ≤ Fintype.card V) :
    SourceConsistent (lottery ht hn) := by
  intro T i h
  obtain ⟨j, hj⟩ := zero_exists ht T
  have hi : loss c T i = 0 := (h.2 _ (source_of_zero hj)) ▸ hj
  have he (a : V) : loss c T a = 0 ↔ a = i :=
    ⟨fun e ↦ h.2 _ (source_of_zero e), fun e ↦ e.symm ▸ hi⟩
  have eq : wins (loss c T) univ = 1 := by simp [wins, win, he]
  change pay (loss c T) i / _ = 1
  rw [pay, units, eq, ite_eq_left rfl, hi]
  simp [win, (budget_pos hn).ne']

private theorem compare (hn : 5 ≤ Fintype.card V) (hk : S.card ≤ 3)
    (ht : 0 < ∑ i ∈ S, f i)
    (ha : Tally (Fintype.card V) (Fintype.card V - 1) (wins f univ) (lows f univ))
    (hb : Tally (Fintype.card V) (Fintype.card V - 1) (wins g univ) (lows g univ))
    (hs : ∑ i, f i = ∑ i, g i) (ho : ∀ i ∉ S, f i = g i) :
    ∑ i ∈ S, pay g i ≤ (∑ i ∈ S, pay f i) + limit (Fintype.card V) := by
  have outside (p : ℕ → ℕ) : ∑ i ∈ Sᶜ, p (g i) = ∑ i ∈ Sᶜ, p (f i) :=
    sum_congr rfl fun i hi ↦ congrArg p (ho i (mem_compl.mp hi)).symm
  have out : ∑ i ∈ Sᶜ, g i = ∑ i ∈ Sᶜ, f i := outside id
  rw [← sum_compl_add_sum S, ← sum_compl_add_sum S g, out] at hs
  have b := tally g S
  rw [← Nat.add_left_cancel hs] at b
  have w (h : V → ℕ) : wins h univ = wins h Sᶜ + wins h S := (sum_compl_add_sum S _).symm
  have l (h : V → ℕ) : lows h univ = lows h Sᶜ + lows h S := (sum_compl_add_sum S _).symm
  have ew : wins g Sᶜ = wins f Sᶜ := outside win
  have el : lows g Sᶜ = lows f Sᶜ := outside mild
  rw [sum_pay, sum_pay]
  rw [w f, l f] at ha ⊢
  rw [w g, l g, ew, el] at hb ⊢
  exact units_gain hn hk ht ((Nat.add_le_add_right (tally f Sᶜ).low _).trans_eq
    (card_compl_add_card S)) (tally f S) b ha hb

theorem gain (ht : c.toSimpleGraph.IsTree) (hn : 5 ≤ Fintype.card V) :
    Gain (lottery ht hn) 3 (triplePrice (Fintype.card V)) := by
  intro T U S hk h
  change ∑ i ∈ S, pay (loss c U) i / budget (Fintype.card V) ≤
    (∑ i ∈ S, pay (loss c T) i / budget (Fintype.card V)) +
      limit (Fintype.card V) / budget (Fintype.card V)
  rw [← sum_div, ← sum_div, ← add_div, div_le_div_iff_of_pos_right (budget_pos hn)]
  by_cases eq : loss c T = loss c U
  · rw [eq]
    exact le_add_of_nonneg_right (by linarith [limit_two hn])
  obtain ⟨i, hi, hp⟩ := (effective ht h eq).1
  exact compare hn hk (hp.trans_le (single_le_sum (fun _ _ ↦ Nat.zero_le _) hi))
    (whole ht T) (whole ht U) (Nat.add_right_cancel ((loss_sum ht T).trans (loss_sum ht U).symm))
    (fun _ hi ↦ loss_outside c h hi)

end ScheduleCollusion.Triple
end
