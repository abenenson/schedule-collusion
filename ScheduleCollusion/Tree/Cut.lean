module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Cutting the edges of a tree

We use constancy of every locally constant predicate to express connectivity
inside a finite vertex set. A cut records the unique edge between its parts.
This lets all recursive steps use subsets of one ambient vertex type.
-/

@[expose] public section

namespace ScheduleCollusion.Tree

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {S A B : Finset V} {u v : V}

/-- Propagation of predicates along the edges inside S. -/
def Linked (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ p : V → Prop, (∀ i ∈ S, ∀ j ∈ S, G.Adj i j → (p i ↔ p j)) →
    ∀ i ∈ S, ∀ j ∈ S, p i → p j

/-- A partition with a single crossing edge. -/
structure Cut (G : SimpleGraph V) (S A B : Finset V) (u v : V) : Prop where
  part : S = A ∪ B
  disj : Disjoint A B
  left : u ∈ A
  right : v ∈ B
  edge : G.Adj u v
  only : ∀ i ∈ A, ∀ j ∈ B, G.Adj i j → i = u ∧ j = v

theorem Cut.symm (h : Cut G S A B u v) : Cut G S B A v u := by
  exact ⟨h.part.trans (union_comm _ _), h.disj.symm, h.right, h.left, h.edge.symm,
    fun i hi j hj e ↦ (h.only j hj i hi e.symm).symm⟩

theorem Cut.card (h : Cut G S A B u v) : S.card = A.card + B.card := by
  rw [h.part, card_union_of_disjoint h.disj]

theorem Cut.smaller (h : Cut G S A B u v) : A.card < S.card := by
  rw [h.card]
  exact Nat.lt_add_of_pos_right (card_pos.mpr ⟨v, h.right⟩)

theorem Cut.linked (h : Cut G S A B u v) (hs : Linked G S) : Linked G A := by
  intro p hp i hi j hj pi
  rw [h.part] at hs
  let q := fun x ↦ if x ∈ A then p x else p u
  have he (a : V) (ha : a ∈ A) (b : V) (hb : b ∈ B) (e : G.Adj a b) : q a ↔ q b := by
    simp [q, disjoint_left.mp h.disj.symm hb, (h.only a ha b hb e).1]
  have hq : ∀ a ∈ A ∪ B, ∀ b ∈ A ∪ B, G.Adj a b → (q a ↔ q b) := by
    intro a ha b hb e
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · simpa only [q, ha, hb, ↓reduceIte] using hp a ha b hb e
    · exact he a ha b hb e
    · exact (he b hb a ha e.symm).symm
    simp [q, disjoint_left.mp h.disj.symm ha, disjoint_left.mp h.disj.symm hb]
  have hji := hs q hq i (mem_union_left _ hi) j (mem_union_left _ hj)
  simpa [q, hi, hj] using hji (by simp [q, hi, pi])

theorem linked_univ [Fintype V] (ht : G.Connected) : Linked G univ := by
  intro p hp i hi j hj pi
  clear hi hj
  obtain ⟨w⟩ := ht i j
  induction w with
  | nil => exact pi
  | @cons a b c e w ih => exact ih ((hp a (mem_univ _) b (mem_univ _) e).mp pi)

/-- In an acyclic graph a prescribed edge separates its endpoints. -/
theorem cut_edge (ht : G.IsAcyclic) (hu : u ∈ S) (hv : v ∈ S) (e : G.Adj u v) :
    ∃ A B, Cut G S A B u v := by
  let H := G.deleteEdges {s(u, v)}
  let p := H.Reachable u
  have hnv : ¬ p v := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht e)
  refine ⟨S.filter p, S.filter (fun i ↦ ¬ p i),
    (filter_union_filter_not_eq p S).symm, ?_, mem_filter.mpr ⟨hu, .refl _⟩,
    mem_filter.mpr ⟨hv, hnv⟩, e, ?_⟩
  · exact disjoint_left.mpr fun _ hi hj ↦ (mem_filter.mp hj).2 (mem_filter.mp hi).2
  intro i hi j hj hij
  have eq : s(i, j) = s(u, v) := by
    by_contra hn
    have he : H.Adj i j := deleteEdges_adj.mpr ⟨hij, hn⟩
    exact (mem_filter.mp hj).2 ((mem_filter.mp hi).2.trans he.reachable)
  exact (Sym2.eq_iff.mp eq).resolve_right fun h ↦ hnv (h.1 ▸ (mem_filter.mp hi).2)

theorem cut_at (ht : G.IsAcyclic) (hs : Linked G S) (hu : u ∈ S) (hn : S ≠ {u}) :
    ∃ A B v, Cut G S A B u v := by
  have hnbr : ∃ v ∈ S, G.Adj u v := by
    by_contra! h
    have hc (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ S) (e : G.Adj a b) :
        a = u ↔ b = u :=
      ⟨fun eq ↦ (h b hb (eq ▸ e)).elim, fun eq ↦ (h a ha (eq ▸ e.symm)).elim⟩
    apply hn
    ext i
    rw [mem_singleton]
    exact ⟨fun hi ↦ hs (· = u) hc u hu i hi rfl, fun e ↦ e.symm ▸ hu⟩
  obtain ⟨v, hv, e⟩ := hnbr
  obtain ⟨A, B, h⟩ := cut_edge ht hu hv e
  exact ⟨A, B, v, h⟩

end ScheduleCollusion.Tree
