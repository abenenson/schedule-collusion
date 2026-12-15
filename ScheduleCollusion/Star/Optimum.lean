module

public import ScheduleCollusion.Star.Recurrence

/-!
# Monotone pair optimum on a star

At the empty set the centre wins outright. With any leaf victories the
centre gets zero and the recurrence pays the leaves by their results.
-/

@[expose] public section

noncomputable section
namespace ScheduleCollusion

open Finset SimpleGraph
open scoped Classical

namespace Star

variable {m : ℕ}

private def pay (W : Finset (Fin m)) : Option (Fin m) → ℝ
  | none => if W = ∅ then 1 else 0
  | some i => if W = ∅ then 0 else if i ∈ W then winner m W.card else loser m W.card

private theorem pay_nonneg (hm : 2 ≤ m) (W : Finset (Fin m)) (i : Option (Fin m)) :
    0 ≤ pay W i := by
  have hk : W.card ≤ m := by simpa using card_le_univ W
  cases i with
  | none => rw [pay]; split <;> norm_num
  | some i =>
    rw [pay]
    split
    · exact le_rfl
    split
    · exact winner_nonneg hm hk
    · exact loser_nonneg hm hk

private theorem pay_sum (hm : 2 ≤ m) (W : Finset (Fin m)) : ∑ i, pay W i = 1 := by
  rw [Fintype.sum_option]
  rcases W.eq_empty_or_nonempty with rfl | h
  · simp [pay]
  have hk : W.card ≤ m := by simpa using card_le_univ W
  simp only [pay, ite_eq_right h.ne_empty, zero_add]
  rw [← sum_add_sum_compl W, sum_ite_of_true (fun i hi ↦ hi),
    sum_ite_of_false (fun i hi ↦ mem_compl.mp hi)]
  simpa only [sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin, Nat.cast_sub hk]
    using normalized hm (card_pos.mpr h) hk

private theorem add_leaf (hm : 2 ≤ m) {W : Finset (Fin m)} {i : Fin m} (hi : i ∉ W) :
    pay (insert i W) none ≤ pay W none ∧
    pay W (some i) ≤ pay (insert i W) (some i) ∧
    pay (insert i W) none + pay (insert i W) (some i) =
      pay W none + pay W (some i) + step W.card * price m := by
  rcases W.eq_empty_or_nonempty with rfl | h
  · simp [pay, winner_one hm, step]
  simp [pay, h.ne_empty, hi, card_insert_of_notMem hi, winner, (increment hm W.card).1]

/-- The alternating changes attain the bound for every number of leaves. -/
theorem upper (hm : 2 ≤ m) : price m ∈ monotoneBounds (graph m) 2 := by
  let r : Rule (graph m) := {
    p := fun T ↦ pay (winners T)
    nonneg := fun _ ↦ pay_nonneg hm _
    sum_one := fun _ ↦ pay_sum hm _ }
  have add (T U : Outcome (graph m)) (i : Fin m) (hf : Flip T U none (some i)) :
      r.p U none ≤ r.p T none ∧ r.p T (some i) ≤ r.p U (some i) ∧
      r.p U none + r.p U (some i) = r.p T none + r.p T (some i) +
        step (winners T).card * price m := by
    obtain ⟨hi, he⟩ := winners_flip hf
    simp only [r, he]
    exact add_leaf hm hi
  refine ⟨r, ?_, ?_, (pairGain_iff _ _).mp ⟨price_nonneg hm, ?_⟩⟩
  · rintro T (_ | i) hi
    · simp [r, pay, center_source.mp hi.1]
    · simp [r, pay, unique_leaf.mp hi, winner_one hm]
  · rintro T U (_ | i) (_ | j) hf
    · exact (T.asymm hf.1 hf.1).elim
    · exact (add T U j hf).1
    · exact (add U T i hf.symm).2.1
    · simpa [graph] using Outcome.scheduled hf.1
  · rintro T U (_ | i) (_ | j) hf
    · exact (T.asymm hf.1 hf.1).elim
    · rw [(add T U j hf).2.2]
      exact add_le_add_right (increment hm _).2 _
    · linarith [(add U T i hf.symm).2.2, (increment hm (winners U).card).1, price_nonneg hm]
    · simpa [graph] using Outcome.scheduled hf.1

end Star

/-- For m ≥ 2 leaves the monotone optimum is strictly positive.
Without monotonicity the optimum is zero from three leaves on.
With two leaves this is the three-vertex path, of price one half in both models. -/
theorem alpha_star_monotone {m : ℕ} (hm : 2 ≤ m) :
    IsLeast (monotoneBounds (starGraph (none : Option (Fin m))) 2)
      (((m : ℝ) - 1) / (m * 2 ^ (m - 2))) := by
  refine ⟨Star.upper hm, ?_⟩
  rintro a ⟨r, hc, hr, hg⟩
  exact Star.lower hm hc hr ((pairGain_iff _ _).mpr hg)

end ScheduleCollusion
end
