module

public import ScheduleCollusion.Marks
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Sigma

/-!
# Losses under internal changes

Every match contributes once to total losses. Outsiders' lists of beaters
are fixed under internal changes. A single reversal adds one beater to the
thrower's list and deletes it from the other endpoint's list.
-/

@[expose] public section

noncomputable section
namespace ScheduleCollusion

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {T U : Outcome G}
  {i j : V} {S : Finset V}

/-- All players who beat i. -/
def beaters (T : Outcome G) (i : V) : Finset V := univ.filter fun j ↦ T.beats j i

@[simp] theorem mem_beaters : j ∈ beaters T i ↔ T.beats j i := by
  simp [beaters]

@[simp] theorem zero_losses : (beaters T i).card = 0 ↔ IsSource T i := by
  simp [card_eq_zero, eq_empty_iff_forall_notMem, IsSource]

theorem total_losses (T : Outcome G) :
    ∑ i, (beaters T i).card = G.edgeSet.ncard := by
  rw [← card_sigma, ← Set.fintypeCard_eq_ncard, ← edgeFinset_card]
  apply card_bij (fun p _ ↦ s(p.1, p.2))
  · intro p hp
    exact mem_edgeFinset.mpr (G.mem_edgeSet.mpr
      (Outcome.scheduled (mem_beaters.mp (mem_sigma.mp hp).2)).symm)
  · rintro ⟨i, j⟩ h ⟨a, b⟩ h' eq
    have e : s(i, j) = s(a, b) := eq
    rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (T.asymm (mem_beaters.mp (mem_sigma.mp h).2)
        (mem_beaters.mp (mem_sigma.mp h').2)).elim
  · rintro ⟨i, j⟩ h
    rcases T.adj.mp (G.mem_edgeSet.mp (mem_edgeFinset.mp h)) with e | e
    · exact ⟨⟨j, i⟩, mem_sigma.mpr ⟨mem_univ _, mem_beaters.mpr e⟩, Sym2.eq_swap⟩
    · exact ⟨⟨i, j⟩, mem_sigma.mpr ⟨mem_univ _, mem_beaters.mpr e⟩, rfl⟩

theorem Internal.beaters_eq (h : Internal T U S) (hi : i ∉ S) :
    beaters T i = beaters U i := by
  ext j
  rw [mem_beaters, mem_beaters]
  exact ⟨fun e ↦ (U.adj.mp (Outcome.scheduled e)).resolve_right
      (fun f ↦ hi (h _ _ e f).2),
    fun e ↦ (T.adj.mp (Outcome.scheduled e)).resolve_right (fun f ↦ hi (h.symm _ _ e f).2)⟩

theorem Flip.beaters_insert (h : Flip T U i j) : beaters U i = insert j (beaters T i) := by
  ext k
  rw [mem_insert, mem_beaters, mem_beaters]
  constructor
  · intro e
    rcases T.adj.mp (Outcome.scheduled e) with a | b
    · exact .inr a
    · exact .inl (h.2.2 _ _ b e).2
  · rintro (rfl | e)
    · exact h.2.1
    · exact h.keep e (.inr (Outcome.scheduled h.1).ne)

theorem Flip.losses_succ (h : Flip T U i j) :
    (beaters U i).card = (beaters T i).card + 1 := by
  rw [h.beaters_insert, card_insert_of_notMem]
  exact fun he ↦ T.asymm h.1 (mem_beaters.mp he)

end ScheduleCollusion
end
