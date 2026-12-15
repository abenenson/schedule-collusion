module

public import ScheduleCollusion.Tree.Cut

/-!
# Rooted views of a tree

A tip is a single vertex. In `add a b` the root of b becomes a child
of the root of a. The two elementary changes of view are interchanging
siblings and moving the root across an edge.
-/

@[expose] public section

namespace ScheduleCollusion.Tree

open Finset
open scoped Classical

/-- A rooted tree with an ordering of the children. -/
inductive Shape
  | tip
  | add (a b : Shape)
  deriving DecidableEq, Repr

open Shape

/-- Number of vertices. -/
def Shape.size : Shape → ℕ
  | tip => 1
  | add a b => a.size + b.size

/-- Sum of depths. -/
def Shape.depth : Shape → ℕ
  | tip => 0
  | add a b => a.depth + b.depth + b.size

/-- Build a rooted tree from its list of children. -/
def rose : List Shape → Shape
  | [] => tip
  | b :: xs => add (rose xs) b

theorem Shape.positive (a : Shape) : 0 < a.size := by
  induction a with
  | tip => exact Nat.one_pos
  | add a b ih _ => exact Nat.add_pos_left ih _

theorem Shape.children (a : Shape) : ∃ xs, a = rose xs := by
  induction a with
  | tip => exact ⟨[], rfl⟩
  | add a b ih _ =>
    obtain ⟨xs, rfl⟩ := ih
    exact ⟨b :: xs, rfl⟩

variable {V : Type*} {G : SimpleGraph V} {S A B C D : Finset V} {r u v : V}
  {a b c : Shape}

/-- A recursive description of an induced subtree with its specified root. -/
inductive Fits (G : SimpleGraph V) : Finset V → V → Shape → Prop
  | tip (r : V) : Fits G {r} r .tip
  | grow {S A B : Finset V} {u v a b} :
    Cut G S A B u v → Fits G A u a → Fits G B v b → Fits G S u (.add a b)

/-- A shape available by choosing a root and ordering the branches. -/
def View (G : SimpleGraph V) (S : Finset V) (a : Shape) := ∃ u, Fits G S u a

theorem Fits.card (h : Fits G S u a) : S.card = a.size := by
  induction h with
  | tip => exact card_singleton _
  | grow k _ _ il ir => rw [k.card, il, ir, size]

theorem Fits.root (h : Fits G S u a) : u ∈ S := by
  cases h with
  | tip => exact mem_singleton_self _
  | grow k _ _ => rw [k.part]; exact mem_union_left _ k.left

theorem linked_fits {S : Finset V} {u : V} (ht : G.IsAcyclic) (hs : Linked G S) (hu : u ∈ S) :
    ∃ a, Fits G S u a := by
  by_cases he : S = {u}
  · subst S
    exact ⟨_, .tip u⟩
  obtain ⟨A, B, v, h⟩ := cut_at ht hs hu he
  obtain ⟨a, ha⟩ := linked_fits ht (h.linked hs) h.left
  obtain ⟨b, hb⟩ := linked_fits ht (h.symm.linked hs) h.right
  exact ⟨_, .grow h ha hb⟩
termination_by S.card
decreasing_by
  · exact h.smaller
  · exact h.symm.smaller

theorem View.rotate (h : View G S (add a b)) : View G S (add b a) := by
  obtain ⟨r, hr⟩ := h
  cases hr with
  | grow k ha hb => exact ⟨_, .grow k.symm hb ha⟩

private theorem swap_cuts (h : Cut G S D C r v) (k : Cut G D A B r u) :
    Cut G S (A ∪ C) B r u ∧ Cut G (A ∪ C) A C r v := by
  have hd := h.disj
  rw [k.part, disjoint_union_left] at hd
  have ha : A ⊆ D := k.part.symm ▸ subset_union_left
  have hb : B ⊆ D := k.part.symm ▸ subset_union_right
  refine ⟨⟨?_, disjoint_union_left.mpr ⟨k.disj, hd.2.symm⟩, mem_union_left _ k.left,
    k.right, k.edge, ?_⟩, rfl, hd.1, k.left, h.right, h.edge, ?_⟩
  · rw [h.part, k.part, union_right_comm]
  · intro i hi j hj e
    rcases mem_union.mp hi with hi | hi
    · exact k.only i hi j hj e
    have he := (h.only j (hb hj) i hi e.symm).1
    exact (disjoint_left.mp k.disj k.left (he ▸ hj)).elim
  exact fun i hi j hj ↦ h.only i (ha hi) j hj

theorem Fits.swap (h : Fits G S r (add (add a b) c)) : Fits G S r (add (add a c) b) := by
  cases h with
  | grow h hab hc =>
    cases hab with
    | grow k ha hb =>
      obtain ⟨p, q⟩ := swap_cuts h k
      exact .grow p (.grow q ha hc) hb

theorem View.swap (h : View G S (add (add a b) c)) : View G S (add (add a c) b) := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, hr.swap⟩

theorem Fits.perm {xs ys : List Shape} (h : Fits G S r (rose xs)) (p : xs.Perm ys) :
    Fits G S r (rose ys) := by
  induction p generalizing S with
  | nil => exact h
  | cons _ _ ih =>
    rw [rose] at h ⊢
    cases h with
    | grow k ha hb => exact .grow k (ih ha) hb
  | swap => exact h.swap
  | trans _ _ ih ik => exact ik (ih h)

theorem rose_perm {xs ys : List Shape} (p : xs.Perm ys) :
    (rose xs).size = (rose ys).size ∧ (rose xs).depth = (rose ys).depth := by
  induction p with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => simp only [rose, size, depth, ih.1, ih.2, and_self]
  | swap => simp only [rose, size, depth]; constructor <;> omega
  | trans _ _ ih ik => exact ⟨ih.1.trans ik.1, ih.2.trans ik.2⟩

end ScheduleCollusion.Tree
