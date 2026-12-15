module

public import ScheduleCollusion.Tree.Monotone
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Tactic.FinCases

/-!
# A monotone zero rule without a perfect matching
-/

@[expose] public section

namespace ScheduleCollusion

open SimpleGraph
open ScheduleCollusion.Tree ScheduleCollusion.Tree.Table

/-- Three pendant leaves at 0 and a three-edge arm 0–4–5–6. -/
def broomSeven : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun i j ↦ (i = 0 ∧ j ≤ 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 6)

instance : DecidableRel broomSeven.Adj := by
  unfold broomSeven
  infer_instance

/-- Numerators in vertex order, one four-bit digit per player starting at the low end. -/
def Tree.broomRows : Table where
  parents := [0, 0, 0, 0, 4, 5]
  den := 6
  gain := 0
  width := 4
  join := false
  rows := [
    [0x6, 0x60, 0x600, 0x222000, 0x6000, 0x220200,
     0x220020, 0x2220, 0x60000, 0x202200, 0x202020, 0x20220,
     0x200220, 0x22020, 0x22200, 0x600000, 0x2220, 0x4000020,
     0x4000200, 0x402000, 0x4002000, 0x400200, 0x400020, 0x2220,
     0x600000, 0x202200, 0x202020, 0x200220, 0x200220, 0x202020,
     0x202200, 0x600000],
    [0x1113, 0x1122, 0x1212, 0x2000112, 0x2112, 0x2001012,
     0x2001102, 0x2220, 0x1113, 0x2000022, 0x2000202, 0x20220,
     0x2002002, 0x22020, 0x22200, 0x6000000, 0x2220, 0x4000020,
     0x4000200, 0x4002000, 0x4002000, 0x4000200, 0x4000020, 0x2220,
     0x6000000, 0x2002200, 0x2002020, 0x200220, 0x2000220, 0x202020,
     0x202200, 0x6000000]]

private theorem first_block : broomRows.block 0 = true := by decide +kernel
private theorem last_block : broomRows.block 1 = true := by decide +kernel

private theorem broom_checked : broomRows.check = true := by
  change broomRows.batches 2 = true
  simp only [Table.batches, Bool.and_true, first_block, last_block]
  decide +kernel

private theorem broom_tree : broomSeven.IsTree := by
  have e : broomSeven.Adj 0 4 := by decide
  have f : broomSeven.Adj 4 5 := by decide
  have g : broomSeven.Adj 5 6 := by decide
  have reach (i : Fin 7) : broomSeven.Reachable 0 i := by
    fin_cases i
    · exact Reachable.refl _
    · exact (show broomSeven.Adj 0 1 by decide).reachable
    · exact (show broomSeven.Adj 0 2 by decide).reachable
    · exact (show broomSeven.Adj 0 3 by decide).reachable
    · exact e.reachable
    · exact e.reachable.trans f.reachable
    · exact e.reachable.trans (f.reachable.trans g.reachable)
  refine isTree_iff_connected_and_card.mpr
    ⟨⟨fun i j ↦ (reach i).symm.trans (reach j)⟩, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide +kernel

/-- A perfect matching is sufficient but unnecessary for zero monotone pair price. -/
theorem broomSeven_example :
    broomSeven.IsTree ∧ (∀ M : broomSeven.Subgraph, ¬ M.IsPerfectMatching) ∧
      IsLeast (monotoneBounds broomSeven 2) 0 := by
  refine ⟨broom_tree, ?_, ?_, ?_⟩
  · intro M hm
    obtain ⟨n, eq⟩ := hm.even_card
    rw [Fintype.card_fin] at eq
    omega
  · have eq : broomSeven = broomRows.graph := by
      ext i j
      let : DecidableRel (fun i j : Fin 7 ↦ broomRows.graph.Adj i j) :=
        fun a b ↦ (inferInstance : DecidableRel broomRows.graph.Adj) a b
      revert i j
      decide
    rw [eq]
    obtain ⟨r, hc, hg, _, hm⟩ := broomRows.sound_with_throws broom_checked
    refine ⟨r, hc, hm (by decide +kernel), (pairGain_iff _ _).mp ?_⟩
    rw [show broomRows.gain = 0 from rfl, Nat.cast_zero, zero_div] at hg
    exact hg
  · rintro _ ⟨_, _, _, hg⟩
    exact hg.nonneg

end ScheduleCollusion
