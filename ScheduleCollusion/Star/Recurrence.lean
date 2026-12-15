module

public import ScheduleCollusion.Star.Dual
public import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The star recurrence

At positive rank k each losing leaf gets `loser m k`. On changing to a win
it gains the full price if the new rank is even and zero otherwise. The
rank-zero value of `loser` is a boundary condition for the recurrence.
-/

@[expose] public section

noncomputable section
namespace ScheduleCollusion.Star

open Finset

variable {m k : ℕ}

/-- Unspent part of the initial imbalance after the first k ranks. -/
def rest (m k : ℕ) : ℝ :=
  (m - 1 : ℝ) / m - (∑ j ∈ range k, ((m - 1).choose j : ℝ) * step j) * price m

/-- Losing share at rank k ≥ 1, extended by one at rank zero. -/
def loser (m k : ℕ) : ℝ :=
  1 / m + (-1 : ℝ) ^ k * rest m k / (m - 1).choose k

/-- Winning share at rank k ≥ 1. -/
def winner (m k : ℕ) : ℝ :=
  loser m (k - 1) + step (k - 1) * price m

theorem increment (hm : 2 ≤ m) (k : ℕ) :
    0 ≤ step k * price m ∧ step k * price m ≤ price m := by
  unfold step
  split <;> simp [price_nonneg hm]

private theorem rest_succ (m k : ℕ) :
    rest m (k + 1) = rest m k - (m - 1).choose k * (step k * price m) := by
  rw [rest, rest, sum_range_succ]
  ring

private theorem rest_last (hm : 2 ≤ m) : rest m m = 0 := by
  let S := (univ : Finset (Fin (m - 1)))
  have cs : S.card = m - 1 := by simp [S]
  have h := step_sum (S := S) (card_pos.mp (by rw [cs]; omega))
  rw [sum_powerset_apply_card, cs, Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.sub_sub] at h
  simp only [nsmul_eq_mul, Nat.reduceAdd] at h
  have hp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [rest, h, price]
  field_simp
  ring

private theorem rest_bounds (hm : 2 ≤ m) (hk : k ≤ m) :
    0 ≤ rest m k ∧ rest m k ≤ (m - 1 : ℝ) / m := by
  have mono : Antitone (rest m) := by
    apply antitone_nat_of_succ_le
    intro j
    rw [rest_succ]
    exact sub_le_self _ (mul_nonneg (by positivity) (increment hm j).1)
  exact ⟨(rest_last hm).symm.trans_le (mono hk), by simpa [rest] using mono (Nat.zero_le k)⟩

private theorem choose_lower {n : ℕ} (hk : 0 < k) (hn : k < n) : n ≤ n.choose k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (show k ≤ n by omega) with rfl | h
    · simp
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [Nat.choose_succ_succ]
      have := Nat.choose_pos (show j ≤ n by omega)
      have := ih h
      omega

private theorem price_le (hm : 2 ≤ m) : price m ≤ 1 / m := by
  have hp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have le := Nat.choose_succ_le_two_pow (m - 2) 1
  rw [Nat.choose_one_right, show m - 2 + 1 = m - 1 by omega] at le
  have h : (m : ℝ) - 1 ≤ 2 ^ (m - 2) := by
    have e : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← e]
    exact_mod_cast le
  rw [price, div_le_div_iff₀ (by positivity) hp, one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left h hp.le

theorem loser_zero (hm : 2 ≤ m) : loser m 0 = 1 := by
  have hp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  simp [loser, rest]
  field_simp
  ring

private theorem scaled (hm : 2 ≤ m) (hk : k ≤ m) :
    ((m - 1).choose k : ℝ) * (loser m k - 1 / m) = (-1 : ℝ) ^ k * rest m k := by
  rcases eq_or_lt_of_le hk with rfl | h
  · simp [Nat.choose_eq_zero_of_lt (show k - 1 < k by omega), rest_last hm]
  have hp : (0 : ℝ) < (m - 1).choose k := by
    exact_mod_cast Nat.choose_pos (show k ≤ m - 1 by omega)
  rw [loser, add_sub_cancel_left]
  field_simp

theorem loser_nonneg (hm : 2 ≤ m) (hk : k ≤ m) : 0 ≤ loser m k := by
  by_cases h₀ : k = 0
  · rw [h₀, loser_zero hm]
    norm_num
  by_cases h₁ : k = m
  · rw [h₁, loser, rest_last hm]
    simp
  have he : rest m k ≤ ((m - 1).choose k : ℝ) * (1 / m) := by
    rcases eq_or_lt_of_le (show k ≤ m - 1 by omega) with rfl | h
    · have eq := rest_succ m (m - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m), rest_last hm, Nat.choose_self,
        Nat.cast_one, one_mul] at eq
      rw [Nat.choose_self, Nat.cast_one, one_mul]
      linarith [(increment hm (m - 1)).2, price_le hm]
    · have le : (m : ℝ) - 1 ≤ (m - 1).choose k := by
        have e : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [← e]
        exact_mod_cast choose_lower (by omega) h
      rw [← mul_div_assoc, mul_one]
      exact (rest_bounds hm hk).2.trans (div_le_div_of_nonneg_right le (by positivity))
  have hp : (0 : ℝ) < (m - 1).choose k := by
    exact_mod_cast Nat.choose_pos (show k ≤ m - 1 by omega)
  apply nonneg_of_mul_nonneg_right _ hp
  have eq := scaled hm hk
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow] at eq
    linarith [(rest_bounds hm hk).1]
  · rw [h.neg_one_pow] at eq
    linarith

theorem winner_nonneg (hm : 2 ≤ m) (hk : k ≤ m) : 0 ≤ winner m k := by
  exact add_nonneg (loser_nonneg hm (by omega : k - 1 ≤ m)) (increment hm _).1

theorem winner_one (hm : 2 ≤ m) : winner m 1 = 1 := by
  simpa [winner, step] using loser_zero hm

/-- The recurrence normalizes the lottery, including the all-winners endpoint. -/
theorem normalized (hm : 2 ≤ m) (h₁ : 0 < k) (h₂ : k ≤ m) :
    (k : ℝ) * winner m k + ((m : ℝ) - k) * loser m k = 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₁.ne'
  have h₃ : j ≤ m - 1 := by omega
  have hp : (0 : ℝ) < (m - 1).choose j := by exact_mod_cast Nat.choose_pos h₃
  have he := scaled hm h₂
  rw [rest_succ, pow_succ] at he
  have eq : ((m - 1).choose (j + 1) : ℝ) * (loser m (j + 1) - 1 / m) +
      ((m - 1).choose j : ℝ) * (winner m (j + 1) - 1 / m) = 0 := by
    rw [winner, Nat.succ_sub_one]
    have hs := scaled hm (by omega : j ≤ m)
    by_cases ho : Even j
    · rw [ho.neg_one_pow] at he hs
      simp only [step, ho, ite_true] at he ⊢
      linarith
    · rw [(Nat.not_even_iff_odd.mp ho).neg_one_pow] at he hs
      linarith
  have bin : ((m - 1).choose (j + 1) : ℝ) * (j + 1 : ℕ) =
      ((m - 1).choose j : ℝ) * ((m : ℝ) - (j + 1 : ℕ)) := by
    have e := Nat.choose_succ_right_eq (m - 1) j
    rw [Nat.sub_sub, Nat.add_comm 1 j] at e
    rw [← Nat.cast_sub h₂]
    exact_mod_cast e
  have hpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have one : (m : ℝ) * (1 / m) = 1 := by field_simp
  apply mul_left_cancel₀ hp.ne'
  linear_combination ((j + 1 : ℕ) : ℝ) * eq - (loser m (j + 1) - 1 / m) * bin +
    ((m - 1).choose j : ℝ) * one

end ScheduleCollusion.Star
end
