module

public import ScheduleCollusion.Losses
public import ScheduleCollusion.Sourceless

/-!
# The sole tree and virtual losses

Record actual losses in the tree component and one virtual loss for every
other player. The sum of these records is always the total field size less
one. An internal change leaves all outside records fixed.
-/

@[expose] public section

noncomputable section
namespace ScheduleCollusion

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Exactly one component is a tree and it has at least three vertices.
Other tree components, including isolated vertices and single edges, are excluded. -/
def SoleTree (G : SimpleGraph V) : Prop :=
  ∃ c : G.ConnectedComponent, c.toSimpleGraph.IsTree ∧ 3 ≤ c.supp.ncard ∧
    ∀ d : G.ConnectedComponent, d.toSimpleGraph.IsTree → d = c

/-- The triple price with n players in total, including players in cyclic components. -/
def triplePrice (n : ℕ) : ℝ := ((n : ℝ) - 3) / (3 * n - 11)

namespace Triple

/-- Losses in the component and unit records elsewhere. -/
def loss (c : G.ConnectedComponent) (T : Outcome G) (i : V) : ℕ :=
  if i ∈ c.supp then (beaters T i).card else 1

variable {c : G.ConnectedComponent} {T U : Outcome G} {i j : V} {S : Finset V}

private def restrictTo (c : G.ConnectedComponent) (T : Outcome G) : Outcome c.toSimpleGraph where
  beats i j := T.beats i.val j.val
  asymm := T.asymm
  adj := T.adj

private theorem loss_inside (c : G.ConnectedComponent) (T : Outcome G) (i : c.supp) :
    loss c T i.val = (beaters (restrictTo c T) i).card := by
  rw [loss, ite_eq_left i.property]
  symm
  apply card_bij fun j _ ↦ j.val
  · exact fun _ h ↦ mem_beaters.mpr ((mem_beaters (T := restrictTo c T)).mp h)
  · exact fun _ _ _ _ eq ↦ Subtype.ext eq
  · intro j hj
    have e := mem_beaters.mp hj
    exact ⟨⟨j, c.mem_supp_of_adj_mem_supp i.property (Outcome.scheduled e).symm⟩,
      mem_beaters.mpr e, rfl⟩

theorem loss_sum (ht : c.toSimpleGraph.IsTree) (T : Outcome G) :
    (∑ i, loss c T i) + 1 = Fintype.card V := by
  let p := fun i ↦ i ∈ c.supp
  have inside : ∑ i : Subtype p, loss c T i.val = c.toSimpleGraph.edgeSet.ncard := by
    rw [← total_losses (restrictTo c T)]
    exact sum_congr rfl (fun i _ ↦ loss_inside c T i)
  have outside : ∑ i : {i // ¬ p i}, loss c T i.val = Fintype.card {i // ¬ p i} := by
    have ho (i : {i // ¬ p i}) : loss c T i.val = 1 := ite_eq_right i.property
    simp [ho]
  rw [← Fintype.sum_subtype_add_sum_subtype p, inside, outside, add_right_comm,
    ht.ncard_edgeSet_add_one, Nat.card_eq_fintype_card]
  rw [Fintype.card_congr (show ↥c ≃ Subtype p from Equiv.refl _)]
  simpa only [sum_const, card_univ, smul_eq_mul, mul_one] using
    Fintype.sum_subtype_add_sum_subtype p (fun _ ↦ (1 : ℕ))

theorem source_of_zero (h : loss c T i = 0) : IsSource T i := by
  unfold loss at h
  split at h
  · exact zero_losses.mp h
  · contradiction

theorem zero_exists (ht : c.toSimpleGraph.IsTree) (T : Outcome G) :
    ∃ i, loss c T i = 0 := by
  by_contra! hn
  have le : ∑ _ : V, 1 ≤ ∑ i, loss c T i :=
    sum_le_sum fun i _ ↦ Nat.one_le_iff_ne_zero.mpr (hn i)
  simp at le
  have := loss_sum ht T
  omega

theorem loss_outside (c : G.ConnectedComponent) (h : Internal T U S) (hi : i ∉ S) :
    loss c T i = loss c U i := by
  rw [loss, loss, h.beaters_eq hi]

theorem loss_move (hf : Flip T U i j) (hi : i ∈ c.supp) :
    loss c U i = loss c T i + 1 ∧ loss c T j = loss c U j + 1 := by
  have hj := c.mem_supp_of_adj_mem_supp hi (Outcome.scheduled hf.1)
  simp only [loss, hi, hj, ite_true]
  exact ⟨hf.losses_succ, hf.symm.losses_succ⟩

/-- If any record changes, a reversed match belongs to the tree component.
In particular both outcomes have a losing insider. -/
theorem effective (ht : c.toSimpleGraph.IsTree) (h : Internal T U S) (hne : loss c T ≠ loss c U) :
    (∃ i ∈ S, 0 < loss c T i) ∧ (∃ j ∈ S, 0 < loss c U j) := by
  have pos {A B : Outcome G} (hi : Internal A B S) (ne : loss c A ≠ loss c B) :
      ∃ i ∈ S, 0 < loss c A i := by
    by_contra! hn
    apply ne
    have eq : ∑ i ∈ Sᶜ, loss c A i = ∑ i ∈ Sᶜ, loss c B i :=
      sum_congr rfl fun i h ↦ loss_outside c hi (mem_compl.mp h)
    have ha := loss_sum ht A
    have hb := loss_sum ht B
    rw [← sum_add_sum_compl S, eq,
      sum_eq_zero (fun i h ↦ Nat.eq_zero_of_le_zero (hn i h))] at ha
    rw [← sum_add_sum_compl S] at hb
    funext i
    by_cases he : i ∈ S
    · have := single_le_sum (s := S) (f := loss c B) (fun j _ ↦ Nat.zero_le _) he
      have := hn i he
      omega
    · exact loss_outside c hi he
  exact ⟨pos h hne, pos h.symm hne.symm⟩

end Triple
end ScheduleCollusion
end
