module

public import ScheduleCollusion.Selection

/-!
# Filling a capped lottery

`Units.fill` increases payments up to any feasible budget. For a budget B
concentrated on s players with unit caps, each gets at least B + 1 − s.
The high-loss share `remainingShare` decreases with the low-loss count.
-/

@[expose] public section

namespace ScheduleCollusion

open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {S : Finset V} {p : V → ℝ} {B : ℝ} {n s t : ℕ}

/-- Payments supported on S have the same total over S and over the field. -/
theorem Units.sum_eq (hp : Units S p) : ∑ i, p i = ∑ i ∈ S, p i := by
  exact (sum_subset (subset_univ S) fun i _ hi ↦ hp.off i hi).symm

/-- Total spending never exceeds the size of the support. -/
theorem Units.sum_le (hp : Units S p) : ∑ i, p i ≤ (S.card : ℝ) := by
  rw [hp.sum_eq]
  simpa using sum_le_sum (s := S) (fun i _ ↦ hp.cap i)

/-- A lower bound at each player in the support from the cap on all the others. -/
theorem Units.floor (hp : Units S p) {i : V} (hi : i ∈ S) :
    (∑ j, p j) + 1 - S.card ≤ p i := by
  have bound : ∑ j ∈ S.erase i, p j ≤ ((S.erase i).card : ℝ) := by
    simpa using sum_le_sum (s := S.erase i) (fun j _ ↦ hp.cap j)
  have eq : ((S.erase i).card : ℝ) + 1 = S.card := by exact_mod_cast card_erase_add_one hi
  rw [hp.sum_eq, ← sum_erase_add S p hi]
  linarith

/-- Raise payments without exceeding the cap, by interpolating with the all-ones
allocation on S. This applies to any family of covering inequalities. -/
theorem Units.fill (hp : Units S p) (lo : ∑ i, p i ≤ B) (hi : B ≤ S.card) :
    ∃ q, Units S q ∧ (∀ i, p i ≤ q i) ∧ ∑ i, q i = B := by
  let c := ∑ i, p i
  rcases lo.eq_or_lt with eq | lt
  · exact ⟨p, hp, fun _ ↦ le_rfl, eq⟩
  have pos : 0 < (S.card : ℝ) - c := sub_pos.mpr (lt.trans_le hi)
  let t := (B - c) / (S.card - c : ℝ)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr lo) pos.le
  have ht' : t ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
  let q := fun i ↦ p i + t * ((if i ∈ S then 1 else 0) - p i)
  have le (i : V) : p i ≤ q i := by
    by_cases h : i ∈ S
    · simpa only [q, h, ↓reduceIte] using
        le_add_of_nonneg_right (a := p i) (mul_nonneg ht (sub_nonneg.mpr (hp.cap i)))
    · simp [q, h, hp.off _ h]
  have hu : Units S q := by
    refine ⟨fun i ↦ (hp.nonneg i).trans (le i), ?_, ?_⟩
    · intro i
      by_cases h : i ∈ S
      · simp only [q, h, ↓reduceIte]
        linarith [mul_le_mul_of_nonneg_right ht' (sub_nonneg.mpr (hp.cap i))]
      · simp [q, h, hp.off _ h]
    · intro i h
      simp [q, h, hp.off _ h]
  refine ⟨q, hu, le, ?_⟩
  have sum : (∑ i : V, if i ∈ S then (1 : ℝ) else 0) = S.card := by simp
  simp only [q, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum]
  change c + t * ((S.card : ℝ) - c) = B
  rw [show t * ((S.card : ℝ) - c) = B - c from div_mul_cancel₀ _ pos.ne']
  linarith

/-- Share of each of the other n − s players after paying one each to s players
when affordable. It is zero if those s players exhaust the budget. -/
def remainingShare (B : ℝ) (n s : ℕ) : ℝ :=
  if (s : ℝ) < B then (B - s) / (n - s : ℝ) else 0

theorem share_nonneg (h : B ≤ n) (s : ℕ) : 0 ≤ remainingShare B n s := by
  unfold remainingShare
  split
  · exact div_nonneg (by linarith) (by linarith)
  · exact le_rfl

theorem share_le_one (h : B ≤ n) (s : ℕ) : remainingShare B n s ≤ 1 := by
  unfold remainingShare
  split
  · exact (div_le_iff₀ (by linarith : 0 < (n : ℝ) - s)).mpr (by linarith)
  · exact zero_le_one

/-- As more players qualify, an unqualified player's share cannot increase. -/
theorem share_anti (h : B ≤ n) (hst : s ≤ t) : remainingShare B n t ≤ remainingShare B n s := by
  have le : (s : ℝ) ≤ t := by exact_mod_cast hst
  by_cases ht : (t : ℝ) < B
  · have hs := le.trans_lt ht
    simp only [remainingShare, ht, hs, ↓reduceIte]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr le)]
  · simpa only [remainingShare, ht, ↓reduceIte] using share_nonneg h s

/-- Losing eligibility cannot improve a unit-capped payment if the eligible count
drops by at most one. No integrality of the budget or special tie-breaking is needed. -/
theorem share_transition (h : B ≤ n) (hst : s ≤ t + 1) {x : ℝ} (hx : 0 ≤ x)
    (hl : min 1 (B + 1 - s) ≤ x) : remainingShare B n t ≤ x := by
  rcases min_le_iff.mp hl with h₁ | h₁
  · exact (share_le_one h _).trans h₁
  unfold remainingShare
  split
  · rename_i ht
    have a : (s : ℝ) ≤ t + 1 := by exact_mod_cast hst
    have b : t + 1 ≤ n := by exact_mod_cast (show t < n by exact_mod_cast ht.trans_le h)
    have c : (t : ℝ) + 1 ≤ n := by exact_mod_cast b
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith [mul_nonneg hx (sub_nonneg.mpr c)]
  · exact hx

end
end ScheduleCollusion
