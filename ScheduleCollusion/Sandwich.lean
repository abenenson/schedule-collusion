module

public import ScheduleCollusion.Formula

/-!
# Bounds from independent sets

The independence number is Mathlib's `G.indepNum`, the maximum number of
pairwise nonadjacent vertices. Each cycle contributes an independent set
of at least a third of its vertices. `K_sandwich` combines this comparison
with the capacity bound.
-/

@[expose] public section

namespace ScheduleCollusion

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {I C : Finset V} {f : V → V}

omit [Fintype V] in
private theorem cycle_independent (h : Cycles G C f) (D : Finset V) (hd : D ⊆ C) :
    ∃ A ⊆ D, G.IsIndepSet A ∧ D.card ≤ 3 * A.card := by
  have sur : C.image f = C := eq_of_subset_of_card_le (image_subset_iff.mpr h.maps)
    (card_image_of_injOn h.inj).ge
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact ⟨∅, subset_rfl, by simp [SimpleGraph.IsIndepSet], by simp⟩
    obtain ⟨j, hj, eq⟩ := mem_image.mp (show i ∈ C.image f by rw [sur]; exact hd hi)
    let F := ({i, j, f i} : Finset V)
    have lt : D \ F ⊂ D := by
      refine ⟨sdiff_subset, fun le ↦ ?_⟩
      exact (mem_sdiff.mp (le hi)).2 (by simp [F])
    obtain ⟨A, ha, hind, card⟩ := ih _ lt (lt.1.trans hd)
    have sub := ha.trans lt.1
    have hn (a : V) (haa : a ∈ A) : ¬ G.Adj i a := by
      intro e
      apply (mem_sdiff.mp (ha haa)).2
      rcases h.induced i (hd hi) a (hd (sub haa)) e with e | e
      · simp [F, e]
      · have he : a = j := h.inj (hd (sub haa)) hj (e.trans eq.symm)
        simp [F, he]
    have ni : i ∉ A := fun he ↦ (mem_sdiff.mp (ha he)).2 (by simp [F])
    refine ⟨insert i A, insert_subset hi sub, ?_, ?_⟩
    · intro a h₁ b h₂ ne e
      rcases mem_insert.mp h₁ with rfl | ha' <;> rcases mem_insert.mp h₂ with rfl | hb'
      · exact ne rfl
      · exact hn _ hb' e
      · exact hn _ ha' e.symm
      · exact hind ha' hb' ne e
    · have h₁ : (D ∩ F).card ≤ 3 := (card_le_card inter_subset_right).trans card_le_three
      have h₂ := card_sdiff_add_card_inter D F
      rw [card_insert_of_notMem ni]
      omega

omit [Fintype V] in
private theorem independent_union (h : Support G I C) {A : Finset V}
    (ha : A ⊆ C) (hi : G.IsIndepSet A) : G.IsIndepSet (I ∪ A : Finset V) := by
  intro i h₁ j h₂ ne e
  rcases mem_union.mp h₁ with h₁ | h₁ <;> rcases mem_union.mp h₂ with h₂ | h₂
  · exact h.independent h₁ h₂ ne e
  · exact h.separated _ h₁ _ (ha h₂) e
  · exact h.separated _ h₂ _ (ha h₁) e.symm
  · exact hi h₁ h₂ ne e

/-- The induced score is between the independence number and three halves of it. -/
theorem J_sandwich (G : SimpleGraph V) :
    (G.indepNum : ℝ) ≤ J G ∧ J G ≤ 3 * G.indepNum / 2 := by
  constructor
  · obtain ⟨A, ha⟩ := G.exists_isNIndepSet_indepNum
    simpa [score, ha.card_eq] using support_le_J (independent_support ha.isIndepSet)
  · obtain ⟨I, C, hs, _, eq⟩ := J_attained G
    obtain ⟨f, hf⟩ := hs.cycles
    obtain ⟨A, ha, hi, le⟩ := cycle_independent hf C (subset_refl _)
    have bound := SimpleGraph.IsIndepSet.card_le_indepNum (independent_union hs ha hi)
    rw [card_union_of_disjoint (hs.disjoint.mono_right ha)] at bound
    have hn : (2 : ℝ) * I.card + C.card ≤ 3 * G.indepNum := by
      exact_mod_cast (show 2 * I.card + C.card ≤ 3 * G.indepNum by omega)
    rw [← eq, score]
    linarith

/-- Every fractional matching spends at most half the number of vertices. -/
theorem K_le_half_card (h : NoTreeComponent G) : K G ≤ (Fintype.card V : ℝ) / 2 := by
  obtain ⟨_, w, _, hw, he⟩ := (K_attained h.sourceless).1
  have le : (∑ i, ∑ j, w i j) ≤ Fintype.card V := by
    simpa using sum_le_sum (s := univ) (fun i _ ↦ hw.capacity i)
  rw [← he, Fractional.mass]
  linarith

/-- The deterministic packing bounds in terms of the ordinary independence number
and the independent-set deficiency. -/
theorem K_sandwich (h : NoTreeComponent G) :
    (G.indepNum : ℝ) - delta G ≤ K G ∧
      K G ≤ min (Fintype.card V / 2 : ℝ) (3 * G.indepNum / 2 - delta G) := by
  obtain ⟨lo, hi⟩ := J_sandwich G
  have eq := K_eq_J_sub_delta h
  exact ⟨by linarith, le_min (K_le_half_card h) (by linarith)⟩

end ScheduleCollusion
