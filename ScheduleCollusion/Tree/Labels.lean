module

public import ScheduleCollusion.Tree.Shape

/-!
# Labels on a rooted view

Two realizations of one shape have a root-preserving isomorphism between
their induced trees. We keep it as an ambient function for summing over
labelled vertices.
-/

@[expose] public section

namespace ScheduleCollusion.Tree

open Finset SimpleGraph
open scoped Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {S A B : Finset V} {R C D : Finset W} {u v : V} {x y : W}
  {f g : V → W} {s : Shape}

/-- The function labels exactly the target set, without repetition, and
preserves and reflects adjacency on the domain. -/
structure Labels (G : SimpleGraph V) (S : Finset V) (H : SimpleGraph W)
    (R : Finset W) (f : V → W) : Prop where
  maps : ∀ i ∈ S, f i ∈ R
  onto : ∀ j ∈ R, ∃ i ∈ S, f i = j
  inj : ∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j
  adj : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j ↔ H.Adj (f i) (f j)

private theorem cross (p : Cut G S A B u v) (q : Cut H R C D x y)
    (hf : Labels G A H C f) (hg : Labels G B H D g) (hx : f u = x) (hy : g v = y)
    {i j : V} (hi : i ∈ A) (hj : j ∈ B) : G.Adj i j ↔ H.Adj (f i) (g j) := by
  subst x y
  constructor
  · intro e
    obtain ⟨rfl, rfl⟩ := p.only i hi j hj e
    exact q.edge
  intro e
  obtain ⟨he, he'⟩ := q.only _ (hf.maps i hi) _ (hg.maps j hj) e
  rw [hf.inj i hi u p.left he, hg.inj j hj v p.right he']
  exact p.edge

theorem Labels.paste (p : Cut G S A B u v) (q : Cut H R C D x y)
    (hf : Labels G A H C f) (hg : Labels G B H D g) (hx : f u = x) (hy : g v = y) :
    ∃ k, Labels G S H R k ∧ k u = x := by
  let k := fun i ↦ if i ∈ A then f i else g i
  have l (i : V) (hi : i ∈ A) : k i = f i := ite_eq_left hi
  have r (i : V) (hi : i ∈ B) : k i = g i := ite_eq_right (disjoint_left.mp p.disj.symm hi)
  have ne (i : V) (hi : i ∈ A) (j : V) (hj : j ∈ B) : k i ≠ k j := by
    rw [l i hi, r j hj]
    exact fun h ↦ disjoint_left.mp q.disj (hf.maps i hi) (h.symm ▸ hg.maps j hj)
  rw [p.part, q.part]
  refine ⟨k, ⟨?_, ?_, ?_, ?_⟩, (l _ p.left).trans hx⟩
  · intro i hi
    rcases mem_union.mp hi with hi | hi
    · rw [l i hi]
      exact mem_union_left _ (hf.maps i hi)
    rw [r i hi]
    exact mem_union_right _ (hg.maps i hi)
  · intro j hj
    rcases mem_union.mp hj with hj | hj
    · obtain ⟨i, hi, he⟩ := hf.onto j hj
      exact ⟨i, mem_union_left _ hi, (l i hi).trans he⟩
    obtain ⟨i, hi, he⟩ := hg.onto j hj
    exact ⟨i, mem_union_right _ hi, (r i hi).trans he⟩
  · intro i hi j hj
    rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
    · rw [l i hi, l j hj]
      exact hf.inj i hi j hj
    · exact fun h ↦ (ne i hi j hj h).elim
    · exact fun h ↦ (ne j hj i hi h.symm).elim
    rw [r i hi, r j hj]
    exact hg.inj i hi j hj
  · intro i hi j hj
    rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
    · rw [l i hi, l j hj]
      exact hf.adj i hi j hj
    · rw [l i hi, r j hj]
      exact cross p q hf hg hx hy hi hj
    · rw [r i hi, l j hj]
      exact cross p.symm q.symm hg hf hy hx hi hj
    rw [r i hi, r j hj]
    exact hg.adj i hi j hj

theorem Fits.labels (h : Fits G S u s) (k : Fits H R x s) :
    ∃ f, Labels G S H R f ∧ f u = x := by
  induction h generalizing R x with
  | tip u =>
    cases k
    exact ⟨fun _ ↦ x, by constructor <;> simp, rfl⟩
  | grow p _ _ ih ik =>
    cases k with
    | grow q ha hb =>
      obtain ⟨f, hf, he⟩ := ih ha
      obtain ⟨g, hg, he'⟩ := ik hb
      exact Labels.paste p q hf hg he he'

variable [Fintype V]

theorem Labels.injective (h : Labels G univ H R f) : Function.Injective f := by
  exact fun i j ↦ h.inj i (mem_univ _) j (mem_univ _)

theorem Labels.full [Fintype W] (h : Labels G univ H univ f) : Nonempty (G ≃g H) := by
  have hs : Function.Surjective f := by
    intro j
    obtain ⟨i, _, e⟩ := h.onto j (mem_univ _)
    exact ⟨i, e⟩
  exact ⟨Equiv.ofBijective f ⟨h.injective, hs⟩,
    fun {i j} ↦ (h.adj i (mem_univ _) j (mem_univ _)).symm⟩

theorem View.iso [Fintype W] (h : View G univ s) (k : View H univ s) :
    Nonempty (G ≃g H) := by
  obtain ⟨_, hf, _⟩ := h.choose_spec.labels k.choose_spec
  exact hf.full

end ScheduleCollusion.Tree
