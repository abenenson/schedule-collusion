module

public import ScheduleCollusion.Triple.Model
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Two marked edges out of a sole source

Root the tree at a vertex of degree at least two. Orient the other components
without sources. The virtual loss sum forces every neighbour of the root
to lose exactly once. Reversals at two such neighbours supply the lower bound
for coalitions of size three.
-/

@[expose] public section

namespace ScheduleCollusion.Triple

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private theorem branching (ht : G.IsTree) (hn : 3 ≤ Nat.card V) :
    ∃ b a d, G.Adj b a ∧ G.Adj b d ∧ a ≠ d := by
  have high : ∃ b, 1 < G.degree b := by
    by_contra! hn'
    have le : ∑ b, G.degree b ≤ ∑ _ : V, 1 := sum_le_sum (fun b _ ↦ hn' b)
    rw [G.sum_degrees_eq_twice_card_edges, edgeFinset_card, Set.fintypeCard_eq_ncard,
      sum_const, card_univ, Fintype.card_eq_nat_card, smul_eq_mul, mul_one] at le
    have := ht.ncard_edgeSet_add_one
    omega
  obtain ⟨b, hb⟩ := high
  rw [← card_neighborFinset_eq_degree] at hb
  obtain ⟨a, ha, d, hd, ne⟩ := one_lt_card.mp hb
  exact ⟨b, a, d, (G.mem_neighborFinset _ _).mp ha, (G.mem_neighborFinset _ _).mp hd, ne⟩

private theorem from_root (hc : G.Connected) (b : V) :
    ∃ T : Outcome G, ∀ i, IsSource T i → i = b := by
  let R := fun i j ↦ G.Adj i j ∧ G.dist i b < G.dist j b
  obtain ⟨T, he⟩ := extend_orientation (G := G) R
    (fun _ _ h h' ↦ h.2.asymm h'.2) (fun _ _ h ↦ h.1)
  refine ⟨T, fun i hi ↦ ?_⟩
  by_contra ne
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist i b
  have hn : ¬ p.Nil := fun e ↦ ne e.eq
  apply hi p.snd (he _ _ ⟨(p.adj_snd hn).symm, ?_⟩)
  have := dist_le p.tail
  have := p.length_tail_add_one hn
  omega

variable {c : G.ConnectedComponent} {b : V}

/-- Any vertex of the only tree component can be made the unique source. -/
theorem root_outcome (ht : c.toSimpleGraph.IsTree)
    (ho : ∀ d : G.ConnectedComponent, d.toSimpleGraph.IsTree → d = c)
    (hb : b ∈ c.supp) : ∃ T : Outcome G, UniqueSource T b := by
  have loc (d : G.ConnectedComponent) :
      ∃ T : Outcome d.toSimpleGraph, ∀ i, IsSource T i → i.val = b := by
    by_cases hd : d = c
    · subst d
      obtain ⟨T, hu⟩ := from_root ht.connected (⟨b, hb⟩ : c)
      exact ⟨T, fun i hi ↦ congrArg Subtype.val (hu i hi)⟩
    obtain ⟨T, hu⟩ := connected_sourceless d.connected_toSimpleGraph (fun he ↦ hd (ho d he))
    exact ⟨T, fun i hi ↦ (hu i hi).elim⟩
  choose F hf using loc
  let R := fun i j ↦ ∃ (d : G.ConnectedComponent) (hi : i ∈ d.supp) (hj : j ∈ d.supp),
    (F d).beats ⟨i, hi⟩ ⟨j, hj⟩
  have ha : ∀ i j, R i j → ¬ R j i := by
    rintro i j ⟨d, hi, hj, e⟩ ⟨d', hj', hi', e'⟩
    obtain rfl := ConnectedComponent.eq_of_common_vertex hi hi'
    exact (F d).asymm e e'
  have hs : ∀ i j, R i j → G.Adj i j := by
    rintro i j ⟨d, hi, hj, e⟩
    exact (F d).adj.mpr (.inl e)
  obtain ⟨T, he⟩ := extend_orientation R ha hs
  have only (i : V) (hi : IsSource T i) : i = b := by
    let d := G.connectedComponentMk i
    have hmem : i ∈ d.supp := rfl
    exact hf d ⟨i, hmem⟩ fun j h ↦ hi j.val (he _ _ ⟨d, j.property, hmem, h⟩)
  obtain ⟨i, hi⟩ := zero_exists ht T
  have h := source_of_zero hi
  exact ⟨T, (only i h) ▸ h, only⟩

private theorem marked_neighbor (ht : c.toSimpleGraph.IsTree)
    (hb : b ∈ c.supp) {T : Outcome G} (hu : UniqueSource T b)
    {a : V} (ha : G.Adj b a) : Mark T b a := by
  have e := (T.adj.mp ha).resolve_right (hu.1 a)
  have le : loss c T a ≤ 1 := by
    by_contra! hn
    have hl (i : V) (_ : i ∈ univ) : 1 ≤ loss c T i + if i = b then 1 else 0 := by
      by_cases he : i = b
      · simp [he]
      have : loss c T i ≠ 0 := fun h ↦ he (hu.2 i (source_of_zero h))
      omega
    have lt := sum_lt_sum hl ⟨a, mem_univ _, by omega⟩
    rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _), loss_sum ht] at lt
    simp at lt
  rw [loss, ite_eq_left (c.mem_supp_of_adj_mem_supp hb ha)] at le
  exact ⟨e, fun j hj ↦ card_le_one.mp le _ (mem_beaters.mpr hj) _ (mem_beaters.mpr e)⟩

/-- A sole source with two distinct neighbours who lost only to it. -/
theorem two_marks (h : SoleTree G) :
    ∃ (T : Outcome G) (b a d : V), UniqueSource T b ∧ Mark T b a ∧ Mark T b d ∧ a ≠ d := by
  obtain ⟨c, ht, hn, ho⟩ := h
  obtain ⟨b, a, d, ha, hd, ne⟩ := branching ht hn
  obtain ⟨T, hu⟩ := root_outcome ht ho b.property
  exact ⟨T, b.val, a.val, d.val, hu, marked_neighbor ht b.property hu ha,
    marked_neighbor ht b.property hu hd, fun eq ↦ ne (Subtype.ext eq)⟩

end ScheduleCollusion.Triple
