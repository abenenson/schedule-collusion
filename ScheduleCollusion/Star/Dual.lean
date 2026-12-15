module

public import ScheduleCollusion.Star.Model
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# The alternating sum bound on a star

For each leaf, pair every outcome where it loses with the outcome where
it wins. The positive changes have odd starting rank. Summing over the cube
eliminates dependence on the individual rule, even for asymmetric rules.
-/

@[expose] public section

noncomputable section
namespace ScheduleCollusion.Star

open Finset
open scoped Classical

/-- The sharp gain on a star with m leaves under monotonicity. -/
def price (m : ℕ) : ℝ := (m - 1 : ℝ) / (m * 2 ^ (m - 2))

/-- Indicator of odd rank, the move to a positive even number of winning leaves. -/
def step (k : ℕ) : ℝ := if Even k then 0 else 1

variable {m : ℕ} {W : Finset (Fin m)} {r : Rule (graph m)} {a : ℝ}

theorem step_sum {α : Type*} {S : Finset α} (hs : S.Nonempty) :
    ∑ W ∈ S.powerset, step W.card = 2 ^ (S.card - 1) := by
  have e (n : ℕ) : step n = (1 - (-1 : ℝ) ^ n) / 2 := by
    by_cases h : Even n
    · norm_num [step, h, h.neg_one_pow]
    · norm_num [step, h, (Nat.not_even_iff_odd.mp h).neg_one_pow]
  have z : ∑ W ∈ S.powerset, (-1 : ℝ) ^ W.card = 0 := by
    exact_mod_cast sum_powerset_neg_one_pow_card_of_nonempty hs
  simp only [e, ← sum_div, sum_sub_distrib, z, sub_zero, sum_const, card_powerset,
    nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have ht : 0 < S.card := card_pos.mpr hs
  rw [div_eq_iff (by norm_num : (2 : ℝ) ≠ 0), ← pow_succ, Nat.sub_add_cancel ht]

theorem price_nonneg (hm : 2 ≤ m) : 0 ≤ price m := by
  have : (2 : ℝ) ≤ m := by exact_mod_cast hm
  unfold price
  exact div_nonneg (by linarith) (by positivity)

private theorem leaves (hc : SourceConsistent r) (hr : MonotoneRule r) (W : Finset (Fin m)) :
    ∑ i, r.p (play W) (some i) = 1 - if W = ∅ then 1 else 0 := by
  have h := r.sum_one (play W)
  rw [Fintype.sum_option] at h
  have eq : r.p (play W) none = if W = ∅ then 1 else 0 := by
    split
    · subst W
      apply hc
      refine ⟨center_source.mpr (winners_play _), ?_⟩
      rintro (_ | i) hi
      · rfl
      · simpa using leaf_source.mp hi
    · exact center_zero hc hr (nonempty_iff_ne_empty.mpr ‹_›)
  rw [← eq]
  linarith

private theorem change (hc : SourceConsistent r) (hr : MonotoneRule r)
    (hg : PairGain r a) {i : Fin m} (hi : i ∉ W) :
    (-1 : ℝ) ^ W.card * (r.p (play W) (some i) - r.p (play (insert i W)) (some i)) ≤
      step W.card * a - if W = ∅ then 1 else 0 := by
  rcases W.eq_empty_or_nonempty with rfl | hw
  · have h₁ := hc (play {i}) (some i) (unique_leaf.mpr (winners_play _))
    have h₂ := leaves hc hr (∅ : Finset (Fin m))
    have le := single_le_sum (s := univ) (f := fun j ↦ r.p (play ∅) (some j))
      (fun j _ ↦ r.nonneg _ _) (mem_univ i)
    rw [h₂] at le
    simpa [step, h₁] using le
  rw [ite_eq_right hw.ne_empty]
  have hf := flip_insert hi
  by_cases he : Even W.card
  · rw [he.neg_one_pow, step, ite_eq_left he]
    linarith [hr _ _ _ _ hf.symm]
  · have le := hg.2 _ _ _ _ hf
    rw [center_zero hc hr hw, center_zero hc hr (insert_nonempty _ _)] at le
    rw [(Nat.not_even_iff_odd.mp he).neg_one_pow, step, ite_eq_right he]
    linarith

private theorem leaf_bound (hm : 2 ≤ m) (hc : SourceConsistent r) (hr : MonotoneRule r)
    (hg : PairGain r a) (i : Fin m) :
    ∑ W ∈ univ.powerset, (-1 : ℝ) ^ W.card * r.p (play W) (some i) ≤
      2 ^ (m - 2) * a - 1 := by
  let S := univ.erase i
  have cs : S.card = m - 1 := by simp [S]
  have hs : S.Nonempty := card_pos.mp (by rw [cs]; omega)
  have eq : univ = insert i S := (insert_erase (mem_univ i)).symm
  rw [eq, sum_powerset_insert (notMem_erase i _), ← sum_add_distrib]
  calc
    _ ≤ ∑ W ∈ S.powerset, (step W.card * a - if W = ∅ then 1 else 0) := by
      apply sum_le_sum
      intro W hw
      have hi : i ∉ W := fun h ↦ notMem_erase _ _ (mem_powerset.mp hw h)
      rw [card_insert_of_notMem hi, pow_succ]
      linarith [change hc hr hg hi]
    _ = _ := by
      rw [sum_sub_distrib, ← sum_mul, step_sum hs, cs]
      simp [Nat.sub_sub]

/-- Every monotone source-consistent star rule pays at least the star price. -/
theorem lower (hm : 2 ≤ m) (hc : SourceConsistent r) (hr : MonotoneRule r)
    (hg : PairGain r a) : price m ≤ a := by
  have hs : (univ : Finset (Fin m)).Nonempty := card_pos.mp (by simp; omega)
  have z : ∑ W ∈ (univ : Finset (Fin m)).powerset, (-1 : ℝ) ^ W.card = 0 := by
    exact_mod_cast sum_powerset_neg_one_pow_card_of_nonempty hs
  have h := sum_le_sum (s := univ) (fun i _ ↦ leaf_bound hm hc hr hg i)
  rw [sum_comm] at h
  simp only [← mul_sum, leaves hc hr, mul_sub, mul_one, sum_sub_distrib, z, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  simp at h
  have hp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [price, div_le_iff₀ (by positivity)]
  linarith

end ScheduleCollusion.Star
end
