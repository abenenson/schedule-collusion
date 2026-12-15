module

public import ScheduleCollusion.Model
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Sourceless orientations

`NoTreeComponent.sourceless` orients a connected component by distance from
one endpoint of a deleted non-bridge. The restored edge gives that endpoint
a loss. The construction is made independently on each component.
-/

@[expose] public section

namespace ScheduleCollusion

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Each connected component contains a cycle. This condition excludes isolated vertices. -/
def NoTreeComponent (G : SimpleGraph V) :=
  ∀ c : G.ConnectedComponent, ¬ c.toSimpleGraph.IsTree

variable [Fintype V]

/-- A partial orientation supported on a schedule extends to an outcome. -/
theorem extend_orientation (R : V → V → Prop) (ha : ∀ i j, R i j → ¬ R j i)
    (hs : ∀ i j, R i j → G.Adj i j) :
    ∃ T : Outcome G, ∀ i j, R i j → T.beats i j := by
  obtain ⟨T⟩ := exists_outcome G
  let Q := fun i j ↦ R i j ∨ (T.beats i j ∧ ¬ R j i)
  have asymm : ∀ {i j}, Q i j → ¬ Q j i := by
    rintro i j (h | ⟨h, hn⟩) (k | ⟨k, kn⟩)
    · exact ha i j h k
    · exact kn h
    · exact hn k
    · exact T.asymm h k
  have adj : ∀ {i j}, G.Adj i j ↔ Q i j ∨ Q j i := by
    intro i j
    constructor
    · intro hij
      have := T.adj.mp hij
      unfold Q
      tauto
    · rintro ((e | ⟨e, _⟩) | (e | ⟨e, _⟩))
      · exact hs i j e
      · exact Outcome.scheduled e
      · exact (hs j i e).symm
      · exact (Outcome.scheduled e).symm
  exact ⟨⟨Q, asymm, adj⟩, fun _ _ e ↦ .inl e⟩

/-- Delete a non-bridge, orient by distance from one endpoint, then give it a loss. -/
theorem connected_sourceless (hc : G.Connected) (h : ¬ G.IsTree) :
    ∃ T : Outcome G, Sourceless T := by
  have hn : ¬ G.IsAcyclic := fun ha ↦ h ⟨hc, ha⟩
  rw [isAcyclic_iff_forall_adj_isBridge] at hn
  push Not at hn
  obtain ⟨x, y, hxy, hb⟩ := hn
  let H := G.deleteEdges {s(x, y)}
  have hh : H.Connected := hc.preconnected.connected_deleteEdges_of_not_isBridge hb
  have hdel : ¬ H.Adj x y := fun e ↦ (deleteEdges_adj.mp e).2 rfl
  let R := fun a b ↦ (H.Adj a b ∧ H.dist a x < H.dist b x) ∨ (a = y ∧ b = x)
  have ha : ∀ i j, R i j → ¬ R j i := by
    rintro i j (⟨e, lt⟩ | ⟨rfl, rfl⟩) (⟨e', lt'⟩ | ⟨he, he'⟩)
    · exact lt.asymm lt'
    · subst i j
      exact hdel e
    · exact hdel e'
    · exact hxy.ne he
  have hs : ∀ i j, R i j → G.Adj i j := by
    rintro i j (⟨e, _⟩ | ⟨rfl, rfl⟩)
    · exact (deleteEdges_adj.mp e).1
    · exact hxy.symm
  obtain ⟨T, ht⟩ := extend_orientation R ha hs
  refine ⟨T, fun i hi ↦ ?_⟩
  by_cases he : i = x
  · exact hi y (ht y i (.inr ⟨rfl, he⟩))
  obtain ⟨p, hp⟩ := hh.exists_walk_length_eq_dist i x
  have hne : ¬ p.Nil := fun e ↦ he e.eq
  refine hi p.snd (ht _ _ (.inl ⟨(p.adj_snd hne).symm, ?_⟩))
  have := dist_le p.tail
  have := p.length_tail_add_one hne
  omega

/-- Every schedule without a tree component admits a sourceless outcome. -/
theorem NoTreeComponent.sourceless (h : NoTreeComponent G) :
    ∃ T : Outcome G, Sourceless T := by
  classical
  have local_exists (c : G.ConnectedComponent) :
      ∃ T : Outcome c.toSimpleGraph, Sourceless T :=
    connected_sourceless c.connected_toSimpleGraph (h c)
  let F := fun c ↦ (local_exists c).choose
  let R := fun i j ↦ ∃ (c : G.ConnectedComponent) (hi : i ∈ c.supp) (hj : j ∈ c.supp),
    (F c).beats ⟨i, hi⟩ ⟨j, hj⟩
  have ha : ∀ i j, R i j → ¬ R j i := by
    rintro i j ⟨c, hi, hj, e⟩ ⟨d, hj', hi', e'⟩
    obtain rfl := ConnectedComponent.eq_of_common_vertex hi hi'
    exact (F c).asymm e e'
  have hs : ∀ i j, R i j → G.Adj i j := by
    rintro i j ⟨c, hi, hj, e⟩
    exact (F c).adj.mpr (.inl e)
  obtain ⟨T, ht⟩ := extend_orientation R ha hs
  refine ⟨T, fun i hi ↦ ?_⟩
  let c := G.connectedComponentMk i
  have hm : i ∈ c.supp := rfl
  exact (local_exists c).choose_spec ⟨i, hm⟩ fun j e ↦
    hi j.val (ht _ _ ⟨c, j.property, hm, e⟩)

end ScheduleCollusion
