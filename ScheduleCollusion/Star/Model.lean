module

public import Mathlib.Combinatorics.SimpleGraph.Star
public import ScheduleCollusion.Sources

/-!
# Outcomes on a star

The centre is `none` and an outcome is specified by the set of leaves
that beat the centre. Under monotonicity the centre must receive zero
whenever any leaf wins.
-/

@[expose] public section

namespace ScheduleCollusion.Star

open Finset SimpleGraph
open scoped Classical

variable {m : ℕ}

/-- The star with m leaves. -/
abbrev graph (m : ℕ) := starGraph (none : Option (Fin m))

/-- The outcome in which exactly the leaves of W win. -/
def play (W : Finset (Fin m)) : Outcome (graph m) where
  beats
    | none, some i => i ∉ W
    | some i, none => i ∈ W
    | _, _ => False
  asymm := by
    rintro (_ | i) (_ | j) <;> simp
  adj := by
    rintro (_ | i) (_ | j) <;> simp [graph, em]
    exact (em _).symm

/-- The set of leaves that beat the centre. -/
noncomputable def winners (T : Outcome (graph m)) : Finset (Fin m) :=
  univ.filter fun i ↦ T.beats (some i) none

variable {T U : Outcome (graph m)} {i : Fin m} {W : Finset (Fin m)}

theorem leaf_source : IsSource T (some i) ↔ i ∈ winners T := by
  rw [winners, mem_filter, and_iff_right (mem_univ _)]
  constructor
  · intro h
    exact (T.adj.mp (starGraph_center_adj' (by simp))).resolve_right (h none)
  · rintro h (_ | j) e
    · exact T.asymm h e
    · simpa [graph] using Outcome.scheduled e

theorem center_source : IsSource T none ↔ winners T = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  simp only [winners, mem_filter, mem_univ, true_and]
  constructor
  · exact fun h i ↦ h (some i)
  · rintro h (_ | i) e
    · exact T.asymm e e
    · exact h i e

theorem unique_leaf : UniqueSource T (some i) ↔ winners T = {i} := by
  rw [eq_singleton_iff_unique_mem, UniqueSource, leaf_source]
  constructor
  · exact fun h ↦ ⟨h.1, fun j hj ↦ Option.some.inj (h.2 _ (leaf_source.mpr hj))⟩
  · refine fun h ↦ ⟨h.1, ?_⟩
    rintro (_ | j) hj
    · exact ((nonempty_iff_ne_empty.mp ⟨i, h.1⟩) (center_source.mp hj)).elim
    · exact congrArg some (h.2 j (leaf_source.mp hj))

@[simp] theorem winners_play (W : Finset (Fin m)) : winners (play W) = W := by
  ext i
  simp only [winners, mem_filter, mem_univ, true_and]
  rfl

theorem flip_insert (hi : i ∉ W) : Flip (play W) (play (insert i W)) none (some i) := by
  refine ⟨hi, mem_insert_self _ _, ?_⟩
  rintro (_ | j) (_ | k) h₁ h₂
  · contradiction
  · exact ⟨rfl, congrArg some ((mem_insert.mp h₂).resolve_right h₁)⟩
  · exact (h₂ (mem_insert_of_mem h₁)).elim
  · contradiction

theorem winners_flip (hf : Flip T U none (some i)) :
    i ∉ winners T ∧ winners U = insert i (winners T) := by
  constructor
  · simpa [winners] using (T.asymm hf.1)
  ext j
  simp only [winners, mem_filter, mem_univ, true_and, mem_insert]
  constructor
  · intro e
    rcases T.adj.mp (Outcome.scheduled e) with h | h
    · exact .inr h
    · exact .inl (Option.some.inj (hf.2.2 _ _ h e).2)
  · rintro (rfl | h)
    · exact hf.2.1
    · exact (U.adj.mp (Outcome.scheduled h)).resolve_right fun e ↦
        (show some j ≠ none by simp) (hf.2.2 _ _ h e).1

variable {r : Rule (graph m)}

/-- A monotone rule gives no mass to the centre once it loses a match. -/
theorem center_zero (hc : SourceConsistent r) (hr : MonotoneRule r) (hw : W.Nonempty) :
    r.p (play W) none = 0 := by
  induction W using Finset.induction_on with
  | empty => simp at hw
  | @insert i W hi ih =>
    apply le_antisymm _ (r.nonneg _ _)
    rcases W.eq_empty_or_nonempty with rfl | h
    · have one := hc (play {i}) (some i) (unique_leaf.mpr (winners_play _))
      have le := r.pair_le_one (play {i}) (show none ≠ some i by simp)
      rw [one] at le
      simpa using le
    · exact (hr _ _ _ _ (flip_insert hi)).trans_eq (ih h)

end ScheduleCollusion.Star
