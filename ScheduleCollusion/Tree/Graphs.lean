module

public import ScheduleCollusion.Tree.Exceptions
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# The exceptional pair prices on paths and the five-vertex fork
-/

@[expose] public section

namespace ScheduleCollusion

open SimpleGraph

/-- A three-leaf star with one arm subdivided. The edges are 01, 02, 03 and 14. -/
def forkGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun i j ↦ (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨ (i = 1 ∧ j = 4)

/-- The three-vertex certificate labels the path in the order 1, 0, 2. -/
def Tree.path3Iso : Tree.path3.graph ≃g pathGraph 3 where
  toEquiv := Equiv.swap (0 : Fin 3) 1
  map_rel_iff' := by
    intro i j
    rw [pathGraph_adj]
    revert i j
    decide

/-- The five-vertex certificate labels the path in the order 2, 0, 1, 3, 4. -/
def Tree.path5Iso : Tree.path5.graph ≃g pathGraph 5 where
  toEquiv := (Equiv.swap (0 : Fin 5) 1).trans (Equiv.swap 0 2)
  map_rel_iff' := by
    intro i j
    rw [pathGraph_adj]
    revert i j
    decide

/-- The certificate and the fork use the same vertex labels. -/
def Tree.forkIso : Tree.fork.graph ≃g forkGraph where
  toEquiv := Equiv.refl (Fin 5)
  map_rel_iff' := by
    intro i j
    rw [forkGraph, fromRel_adj]
    revert i j
    decide

/-- The sharp unrestricted pair price on Mathlib's three-vertex path. -/
theorem alpha_pathGraph_three : IsLeast (bounds (pathGraph 3) 2) (1 / 2) :=
  Tree.alpha_path3_of_iso Tree.path3Iso.symm

/-- The sharp unrestricted pair price on Mathlib's five-vertex path. -/
theorem alpha_pathGraph_five : IsLeast (bounds (pathGraph 5) 2) (1 / 6) :=
  Tree.alpha_path5_of_iso Tree.path5Iso.symm

/-- The sharp unrestricted pair price on the five-vertex fork. -/
theorem alpha_forkGraph : IsLeast (bounds forkGraph 2) (1 / 13) :=
  Tree.alpha_fork_of_iso Tree.forkIso.symm

end ScheduleCollusion
