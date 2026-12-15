module

public import ScheduleCollusion.Tree.Transport
public import ScheduleCollusion.Tree.Dual
public import ScheduleCollusion.Tree.Seeds

/-!
# The three exceptional trees

Each optimum follows by combining the upper and weighted lower certificate
for the same parent array. Transport removes the dependence on labelling.
-/

@[expose] public section

namespace ScheduleCollusion.Tree

open SimpleGraph

private theorem sharp (t : Table) (h : t.check = true) (hd : t.checkDual = true) :
    IsLeast (bounds t.graph 2) ((t.gain : ℝ) / t.den) := by
  obtain ⟨r, hc, hg, _⟩ := t.sound h
  refine ⟨⟨r, hc, (pairGain_iff _ _).mp hg⟩, ?_⟩
  rintro _ ⟨_, c, g⟩
  exact t.force hd c g

/-- Pair price on the three-vertex path. -/
theorem alpha_path3 : IsLeast (bounds path3.graph 2) (1 / 2) := by
  convert sharp path3 path3_checked path3_dual using 1
  norm_num [path3]

/-- Pair price on the five-vertex path. -/
theorem alpha_path5 : IsLeast (bounds path5.graph 2) (1 / 6) := by
  convert sharp path5 path5_checked path5_dual using 1
  norm_num [path5]

/-- Pair price on the five-vertex fork with one branch of length two. -/
theorem alpha_fork : IsLeast (bounds fork.graph 2) (1 / 13) := by
  convert sharp fork fork_checked fork_dual using 1
  norm_num [fork]

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The three-vertex path under any labelling. -/
theorem alpha_path3_of_iso (e : G ≃g path3.graph) :
    IsLeast (bounds G 2) (1 / 2) := by
  rw [bounds_congr e]
  exact alpha_path3

/-- The five-vertex path under any labelling. -/
theorem alpha_path5_of_iso (e : G ≃g path5.graph) :
    IsLeast (bounds G 2) (1 / 6) := by
  rw [bounds_congr e]
  exact alpha_path5

/-- The five-vertex fork with one branch of length two under any labelling. -/
theorem alpha_fork_of_iso (e : G ≃g fork.graph) :
    IsLeast (bounds G 2) (1 / 13) := by
  rw [bounds_congr e]
  exact alpha_fork

end ScheduleCollusion.Tree
