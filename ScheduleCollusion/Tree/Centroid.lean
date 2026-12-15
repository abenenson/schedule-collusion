module

public import ScheduleCollusion.Tree.Shape
public import ScheduleCollusion.Tree.Bridge
public import ScheduleCollusion.Tree.Vertex

/-!
# Centroids and branch decompositions

Minimizing the sum of depths bounds each branch by half the order.
A list of children can then be split into two rooted subtrees meeting
at the centroid. This realizes the two composition lemmas on shapes.
-/

@[expose] public section

namespace ScheduleCollusion.Tree

open Shape Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {r : V}
  {a b : Shape} {xs ys : List Shape}

theorem View.perm (h : View G S (rose xs)) (p : xs.Perm ys) : View G S (rose ys) := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u, hu.perm p⟩

/-- Every rooted view gives a centroid view of the same tree. -/
theorem centroid (h : View G S a) :
    ∃ xs, View G S (rose xs) ∧ ∀ b ∈ xs, 2 * b.size ≤ S.card := by
  have he : ∃ n, ∃ s : Shape, View G S s ∧ s.depth = n := ⟨_, a, h, rfl⟩
  obtain ⟨s, hs, hn⟩ := Nat.find_spec he
  obtain ⟨xs, rfl⟩ := s.children
  refine ⟨xs, hs, ?_⟩
  intro b hb
  have hp := List.perm_cons_erase hb
  have hv := hs.perm hp
  rw [rose] at hv
  have hm := Nat.find_min' he ⟨_, hv.rotate, rfl⟩
  have hd := (rose_perm hp).2
  obtain ⟨_, hf⟩ := hv
  rw [hf.card, size]
  rw [rose, depth] at hd
  rw [depth] at hm
  omega

theorem Fits.separate (h : Fits G S r (rose (xs ++ ys))) :
    ∃ A B, S = A ∪ B ∧ A ∩ B = {r} ∧
      (∀ i ∈ A, ∀ j ∈ B, G.Adj i j → i = r ∨ j = r) ∧
      Fits G A r (rose xs) ∧ Fits G B r (rose ys) := by
  induction xs generalizing S with
  | nil =>
    refine ⟨{r}, S, ?_, singleton_inter_of_mem h.root, ?_, .tip _, h⟩
    · exact (union_eq_right.mpr (singleton_subset_iff.mpr h.root)).symm
    exact fun _ hi _ _ _ ↦ .inl (mem_singleton.mp hi)
  | cons b xs ih =>
    rw [List.cons_append, rose] at h
    cases h with
    | @grow _ D C _ v _ _ k hd hc =>
      obtain ⟨A, B, hp, hi, he, ha, hb⟩ := ih hd
      have sub : B ⊆ D := hp.symm ▸ subset_union_right
      have dis := k.disj
      rw [hp, disjoint_union_left] at dis
      refine ⟨A ∪ C, B, ?_, ?_, ?_, .grow ?_ ha hc, hb⟩
      · rw [k.part, hp, union_right_comm]
      · rw [union_inter_distrib_right, hi, disjoint_iff_inter_eq_empty.mp dis.2.symm,
          union_empty]
      · intro i hi' j hj e
        rcases mem_union.mp hi' with h | h
        · exact he i h j hj e
        exact .inr (k.only j (sub hj) i h e.symm).1
      · exact ⟨rfl, dis.1, ha.root, hc.root, k.edge,
          fun i hi j hj ↦ k.only i (hp.symm ▸ mem_union_left _ hi) j hj⟩

theorem View.card (h : View G S a) : S.card = a.size := by
  exact h.choose_spec.card

/-- A side of an edge cut, rooted at its attachment. -/
def Fringe (G : SimpleGraph V) (S : Finset V) (b : Shape) : Prop :=
  ∃ a, View G S (add a b)

theorem View.fringe (h : View G S (rose xs)) (hb : b ∈ xs) : Fringe G S b := by
  exact ⟨_, h.perm (List.perm_cons_erase hb)⟩

theorem Fringe.child (h : Fringe G S (rose xs)) (hb : b ∈ xs) : Fringe G S b := by
  obtain ⟨a, ha⟩ := h
  exact View.fringe (xs := a :: xs) ha.rotate (List.mem_cons_of_mem _ hb)

theorem View.by_bridge (h : View G S (add a b)) (ht : G.IsAcyclic)
    (ha : 2 ≤ a.size) (hb : 2 ≤ b.size)
    (pa : ∀ A, View G A a → ZeroOn G A) (pb : ∀ B, View G B b → ZeroOn G B) :
    ZeroOn G S := by
  obtain ⟨u, hu⟩ := h
  cases hu with
  | grow k hl hr =>
    rw [k.part]
    exact bridge ht k.left k.right (hl.card.symm ▸ ha) (hr.card.symm ▸ hb)
      k.disj k.edge k.only (pa _ ⟨_, hl⟩) (pb _ ⟨_, hr⟩)

theorem View.by_join (h : View G S (rose (xs ++ ys))) (ht : G.IsAcyclic)
    (pa : ∀ A r, Fits G A r (rose xs) → Joinable G A r)
    (pb : ∀ B, View G B (rose ys) → ZeroOn G B) : ZeroOn G S := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨A, B, rfl, hi, he, ha, hb⟩ := hr.separate
  exact vertex_join ht hi he (pa A r ha) (pb B ⟨_, hb⟩)

end ScheduleCollusion.Tree
