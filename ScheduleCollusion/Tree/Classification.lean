module

public import ScheduleCollusion.Tree.Dispatch
public import ScheduleCollusion.Tree.Exceptions

/-!
# Pair prices on trees

The induction gives a zero rule at every order from six onwards
as well as at orders two and four. At the three remaining small orders the centroid
description identifies a singleton, the five-vertex star or one of
the three exceptional schedules.
-/

public section

namespace ScheduleCollusion.Tree

open Finset SimpleGraph Twig

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private theorem viewed (ht : G.IsTree) : ∃ a, View G univ a := by
  obtain ⟨r⟩ := ht.connected.nonempty
  obtain ⟨a, hv⟩ := linked_fits ht.isAcyclic (linked_univ ht.connected) (mem_univ r)
  exact ⟨a, r, hv⟩

/-- Every tree on at least six players admits a source-consistent rule
with zero pair gain, without a monotonicity requirement. -/
theorem alpha_tree (ht : G.IsTree) (hn : 6 ≤ Fintype.card V) :
    IsLeast (bounds G 2) 0 := by
  obtain ⟨_, hv⟩ := viewed ht
  exact (zero_of_easy ht.isAcyclic hv (.inr (.inr (by rwa [card_univ])))).optimum

/-- Outside the paths of orders three and five and the five-vertex fork,
the unrestricted pair price on every tree is zero. -/
theorem alpha_tree_other (ht : G.IsTree) (h₃ : ¬ Nonempty (G ≃g path3.graph))
    (h₅ : ¬ Nonempty (G ≃g path5.graph)) (hf : ¬ Nonempty (G ≃g fork.graph)) :
    IsLeast (bounds G 2) 0 := by
  obtain ⟨a, hv⟩ := viewed ht
  apply ZeroOn.optimum
  by_cases he : Easy (univ : Finset V).card
  · exact zero_of_easy ht.isAcyclic hv he
  by_contra hn
  have h : Obstacle G univ := by
    refine ⟨ht.isAcyclic, ?_, hn⟩
    intro A b hb hbe _
    exact zero_of_easy ht.isAcyclic hb (hb.card.symm ▸ hbe)
  have hp := a.positive
  rw [← hv.card] at hp
  have hc : (univ : Finset V).card = 1 ∨ (univ : Finset V).card = 3 ∨
      (univ : Finset V).card = 5 := by
    unfold Easy at he
    omega
  rcases hc with h1 | h3 | h5
  · obtain ⟨r, hr⟩ := card_eq_one.mp h1
    exact hn (hr.symm ▸ singleton G r)
  · obtain ⟨ys, hm, hy⟩ := h.menu hv 3 h3
    have eq : menus (catalogue 3) 2 = [[L, L]] := by decide +kernel
    change ys ∈ menus (catalogue 3) 2 at hm
    rw [eq, List.mem_singleton] at hm
    subst ys
    exact h₃ (hy.iso ⟨_, path3_view⟩)
  · obtain ⟨ys, hm, hy⟩ := h.menu hv 5 h5
    have eq : menus (catalogue 5) 4 = [[E, E], [L, L, E], [L, L, L, L]] := by decide +kernel
    change ys ∈ menus (catalogue 5) 4 at hm
    rw [eq] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact h₅ (hy.iso ⟨_, path5_view⟩)
    · exact hf (hy.iso ⟨_, fork_view⟩)
    exact hn (zero_star5 hy)

end ScheduleCollusion.Tree
