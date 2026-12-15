module

public import ScheduleCollusion.Fractional
public import ScheduleCollusion.Marks
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The packing lower bound

`K_attained` maximizes fractional matching weight over all sourceless outcomes.
`packing_bound` sums the crowning inequalities against a maximizing witness.
-/

@[expose] public section

namespace ScheduleCollusion

open Fractional

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Fractional matching masses attainable on marks of a sourceless outcome. -/
def packingValues (G : SimpleGraph V) : Set ℝ :=
  {a | ∃ (T : Outcome G) (w : V → V → ℝ), Sourceless T ∧ Matching (marked T) w ∧ mass w = a}

/-- Largest fractional matching number among the marked graphs of sourceless outcomes.
The maximum is attained whenever such an outcome exists, by `K_attained`. -/
noncomputable def K (G : SimpleGraph V) : ℝ := sSup (packingValues G)

/-- Some sourceless orientation and some fractional matching realize the supremum. -/
theorem K_attained (h : ∃ T : Outcome G, Sourceless T) :
    IsGreatest (packingValues G) (K G) := by
  let C := {T : Outcome G // Sourceless T}
  have : Nonempty C := ⟨h.choose, h.choose_spec⟩
  have opt (c : C) : ∃ w, Matching (marked c.val) w ∧
      ∀ v, Matching (marked c.val) v → mass v ≤ mass w := by
    obtain ⟨w, x, hw, hx, _, _, he⟩ := duality (marked c.val)
    exact ⟨w, hw, fun _ hv ↦ (weak hv hx).trans_eq he.symm⟩
  let w := fun c ↦ (opt c).choose
  obtain ⟨c, hc⟩ := Finite.exists_max fun c ↦ mass (w c)
  have hm : IsGreatest (packingValues G) (mass (w c)) := by
    refine ⟨⟨c.val, w c, c.property, (opt c).choose_spec.1, rfl⟩, ?_⟩
    rintro _ ⟨T, v, ht, hv, rfl⟩
    exact ((opt ⟨T, ht⟩).choose_spec.2 v hv).trans (hc ⟨T, ht⟩)
  rwa [K, hm.csSup_eq]

/-- A pair at a marked edge must already hold the mass required to crown its loser. -/
theorem pair_crowning {r : Rule G} {a : ℝ} (hc : SourceConsistent r) (hg : Gain r 2 a)
    {T : Outcome G} (ht : Sourceless T) (i j : V) (he : (marked T).Adj i j) :
    1 - a ≤ r.p T i + r.p T j := by
  have aux (i j : V) (hm : Mark T i j) : 1 - a ≤ r.p T i + r.p T j := by
    obtain ⟨U, hf⟩ := exists_flip hm.1
    have h := ((pairGain_iff r a).mpr hg).2 T U i j hf
    rw [hc U j (hm.crown ht hf)] at h
    linarith [r.nonneg U i]
  exact he.elim (aux i j) (fun hm ↦ (aux j i hm).trans_eq (add_comm _ _))

/-- The packing inequality for every source-consistent lottery. -/
theorem packing_bound {r : Rule G} {a : ℝ} (hc : SourceConsistent r) (hg : Gain r 2 a)
    (h : ∃ T : Outcome G, Sourceless T) : K G * (1 - a) ≤ 1 := by
  obtain ⟨T, w, ht, hw, he⟩ := (K_attained h).1
  rw [← he]
  exact (hw.bound (r.nonneg T) (pair_crowning hc hg ht)).trans_eq (r.sum_one T)

/-- A pair bound cannot be smaller than the value predicted by positive packing weight. -/
theorem packing_lower {r : Rule G} {a : ℝ} (hc : SourceConsistent r) (hg : Gain r 2 a)
    (h : ∃ T : Outcome G, Sourceless T) (hp : 0 < K G) : 1 - 1 / K G ≤ a := by
  have le : 1 - a ≤ 1 / K G := (le_div_iff₀ hp).mpr (by
    rw [mul_comm]
    exact packing_bound hc hg h)
  linarith

end ScheduleCollusion
