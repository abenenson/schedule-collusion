module

public import ScheduleCollusion.Star.Model
import Mathlib.Tactic.FieldSimp

/-!
# Unrestricted pairs on stars

With two or more leaf wins, pay every losing leaf a fixed amount and
give the remainder to the centre. The endpoints of the changed edge
always have the same joint probability before and after the change.
-/

@[expose] public section

noncomputable section
namespace ScheduleCollusion

open Finset SimpleGraph
open scoped Classical

namespace Star

variable {m : ℕ}

private def free (W : Finset (Fin m)) : Option (Fin m) → ℝ
  | none => if W = ∅ then 1 else if W.card = 1 then 0 else
      ((W.card : ℝ) - 2) / (m - 2 : ℝ)
  | some i => if i ∈ W then (if W.card = 1 then 1 else 0)
      else if 2 ≤ W.card then 1 / (m - 2 : ℝ) else 0

private theorem free_nonneg (hm : 3 ≤ m) (W : Finset (Fin m)) (i : Option (Fin m)) :
    0 ≤ free W i := by
  have h₁ : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) < m - 2 := by linarith
  cases i with
  | none =>
    rw [free]
    split
    · exact zero_le_one
    rename_i hn
    split
    · exact le_rfl
    have : 2 ≤ W.card := by
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
      omega
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast this)) hp.le
  | some i =>
    rw [free]
    split_ifs <;> positivity

private theorem free_sum (hm : 3 ≤ m) (W : Finset (Fin m)) : ∑ i, free W i = 1 := by
  rw [Fintype.sum_option]
  rcases W.eq_empty_or_nonempty with rfl | h
  · simp [free]
  have hk : W.card ≤ m := by simpa using card_le_univ W
  simp only [free, ite_eq_right h.ne_empty]
  rw [← sum_add_sum_compl W, sum_ite_of_true (fun i hi ↦ hi),
    sum_ite_of_false (fun i hi ↦ mem_compl.mp hi)]
  simp only [sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin, Nat.cast_sub hk]
  by_cases he : W.card = 1
  · simp [he]
  have h₂ : 2 ≤ W.card := by have := card_pos.mpr h; omega
  have h₁ : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) < m - 2 := by linarith
  rw [ite_eq_right he, ite_eq_right he, ite_eq_left h₂, mul_zero, zero_add]
  field_simp
  ring

private theorem free_edge {W : Finset (Fin m)} {i : Fin m} (hi : i ∉ W) :
    free (insert i W) none + free (insert i W) (some i) = free W none + free W (some i) := by
  rcases W.eq_empty_or_nonempty with rfl | h
  · simp [free]
  have hp := card_pos.mpr h
  by_cases he : W.card = 1
  · norm_num [free, card_insert_of_notMem hi, he, hi, h.ne_empty]
  have h₂ : 2 ≤ W.card := by omega
  simp [free, card_insert_of_notMem hi, h₂, he, hi, h.ne_empty,
    show W.card ≠ 0 by omega]
  ring

theorem zero (hm : 3 ≤ m) : (0 : ℝ) ∈ bounds (graph m) 2 := by
  let r : Rule (graph m) := {
    p := fun T ↦ free (winners T)
    nonneg := fun _ ↦ free_nonneg hm _
    sum_one := fun _ ↦ free_sum hm _ }
  have add (T U : Outcome (graph m)) (i : Fin m) (hf : Flip T U none (some i)) :
      r.p U none + r.p U (some i) = r.p T none + r.p T (some i) := by
    obtain ⟨hi, he⟩ := winners_flip hf
    simp only [r, he]
    exact free_edge hi
  refine ⟨r, ?_, (pairGain_iff _ _).mp ⟨le_rfl, ?_⟩⟩
  · rintro T (_ | i) hi
    · simp [r, free, center_source.mp hi.1]
    · simp [r, free, unique_leaf.mp hi]
  · rintro T U (_ | i) (_ | j) hf
    · exact (T.asymm hf.1 hf.1).elim
    · exact (add T U j hf).trans_le (le_of_eq (add_zero _).symm)
    · linarith [add U T i hf.symm]
    · simpa [graph] using Outcome.scheduled hf.1

end Star

/-- With three or more leaves the unrestricted pair optimum on a star is zero. -/
theorem alpha_star {m : ℕ} (hm : 3 ≤ m) :
    IsLeast (bounds (starGraph (none : Option (Fin m))) 2) 0 := by
  refine ⟨Star.zero hm, ?_⟩
  rintro a ⟨_, _, h⟩
  exact h.nonneg

end ScheduleCollusion
end
