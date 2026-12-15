module

public import ScheduleCollusion.Cycles
public import ScheduleCollusion.Missing
public import ScheduleCollusion.TheoremA

/-!
# Pair prices for one missing match and for disjoint cycles
-/

@[expose] public section

namespace ScheduleCollusion

open SimpleGraph

variable {V : Type*} [Fintype V]

/-- Deleting a single match from a complete schedule on at least four players
raises the pair price to one half in both rule classes. -/
theorem alpha_delete_one (hn : 4 ≤ Fintype.card V) (u v : V) (hne : u ≠ v) :
    let H := (⊤ : SimpleGraph V).deleteEdges {s(u, v)}
    IsLeast (bounds H 2) (1 / 2) ∧ IsLeast (monotoneBounds H 2) (1 / 2) := by
  intro H
  have : Nonempty V := ⟨u⟩
  obtain ⟨ht, hk⟩ := K_delete_one hn u v hne
  have hp := And.intro (alpha_cyclic ht) (alpha_cyclic_monotone ht)
  rw [hk, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hp
  exact hp

/-- A nonempty disjoint union of cycles on n players has pair price 1 − 2/n
in both rule classes. -/
theorem alpha_two_regular [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsRegularOfDegree 2) :
    IsLeast (bounds G 2) (1 - 2 / (Fintype.card V : ℝ)) ∧
    IsLeast (monotoneBounds G 2) (1 - 2 / (Fintype.card V : ℝ)) := by
  have ht := no_tree_of_degree (G := G) fun i ↦ (h i).ge
  have hp := And.intro (alpha_cyclic ht) (alpha_cyclic_monotone ht)
  rw [K_two_regular h, one_div_div] at hp
  exact hp

end ScheduleCollusion
