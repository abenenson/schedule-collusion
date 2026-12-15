module

public import ScheduleCollusion.TheoremA
public import ScheduleCollusion.Tree.Classification
public import ScheduleCollusion.Tree.Disconnected
public import ScheduleCollusion.Tree.Graphs

/-!
# The unrestricted pair classification

On schedules without a tree component the marking formula applies.
A tree component permits zero gain unless the entire schedule is
one of three exceptional trees.
-/

@[expose] public section

namespace ScheduleCollusion

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Least unrestricted gain bound for pairs. In the presence of a tree
component the three isomorphism tests concern the whole schedule. -/
noncomputable def pairPrice (G : SimpleGraph V) : ℝ :=
  if NoTreeComponent G then 1 - 1 / K G
  else if Nonempty (G ≃g pathGraph 3) then 1 / 2
  else if Nonempty (G ≃g pathGraph 5) then 1 / 6
  else if Nonempty (G ≃g forkGraph) then 1 / 13
  else 0

/-- Complete pair classification on every finite nonempty schedule, for
unrestricted source-consistent rules. The monotone classification on trees
remains open in general. Stars are a solved family. -/
theorem alpha_pair [Nonempty V] (G : SimpleGraph V) :
    IsLeast (bounds G 2) (pairPrice G) := by
  unfold pairPrice
  split
  · exact alpha_cyclic ‹_›
  rename_i h
  split
  · obtain ⟨e⟩ := ‹Nonempty (G ≃g pathGraph 3)›
    exact Tree.alpha_path3_of_iso (e.trans Tree.path3Iso.symm)
  rename_i h₃
  split
  · obtain ⟨e⟩ := ‹Nonempty (G ≃g pathGraph 5)›
    exact Tree.alpha_path5_of_iso (e.trans Tree.path5Iso.symm)
  rename_i h₅
  split
  · obtain ⟨e⟩ := ‹Nonempty (G ≃g forkGraph)›
    exact Tree.alpha_fork_of_iso (e.trans Tree.forkIso.symm)
  rename_i hf
  unfold NoTreeComponent at h
  push Not at h
  by_cases hc : G.Connected
  · obtain ⟨c, ht⟩ := h
    obtain ⟨v, hv⟩ := c.nonempty_supp
    have hm (i : V) : i ∈ c.supp := (ConnectedComponent.sound (hc i v)).trans hv
    let f : G →g c.toSimpleGraph := ⟨fun i ↦ ⟨i, hm i⟩, fun e ↦ e⟩
    have hi : Function.Injective f := fun _ _ he ↦ congrArg Subtype.val he
    exact Tree.alpha_tree_other ⟨hc, ht.isAcyclic.comap f hi⟩
      (fun ⟨e⟩ ↦ h₃ ⟨e.trans Tree.path3Iso⟩)
      (fun ⟨e⟩ ↦ h₅ ⟨e.trans Tree.path5Iso⟩)
      (fun ⟨e⟩ ↦ hf ⟨e.trans Tree.forkIso⟩)
  exact Tree.alpha_tree_component h hc

end ScheduleCollusion
