module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import ScheduleCollusion.SupportLower

/-!
# Bipartite schedules

König's matching and cover give both the packing number and the ordinary
matching number. Orient each matched pair towards the same side of the
bipartition, then remove sources preserving the undirected marks.
-/

@[expose] public section

namespace ScheduleCollusion

open Finset Bipartite SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {S T : Set V} {M : Finset (V × V)} {D : Finset V}

/-- Maximum edge count of a matching subgraph of the finite schedule. -/
noncomputable def matchingNumber (G : SimpleGraph V) : ℕ :=
  sSup {n | ∃ H : G.Subgraph, H.IsMatching ∧ Nat.card H.edgeSet = n}

private theorem matching_le_cover (hd : ∀ i j, G.Adj i j → i ∈ D ∨ j ∈ D)
    {H : G.Subgraph} (hh : H.IsMatching) : Nat.card H.edgeSet ≤ D.card := by
  have witness (e : H.edgeSet) : ∃ i : D, ∃ j, H.Adj i.val j ∧ e.val = s(i.val, j) := by
    obtain ⟨⟨i, j⟩, he⟩ := e
    have hij : H.Adj i j := Subgraph.mem_edgeSet.mp he
    rcases hd i j (H.adj_sub hij) with hi | hj
    · exact ⟨⟨i, hi⟩, j, hij, rfl⟩
    · exact ⟨⟨j, hj⟩, i, hij.symm, Sym2.eq_swap⟩
  choose f g hg he using witness
  have inj : Function.Injective f := by
    intro e d h
    have a := hg e
    rw [h] at a
    exact Subtype.ext (by rw [he e, he d, h, hh.eq_of_adj_left a (hg d)])
  simpa only [Nat.card_eq_fintype_card (α := ↥D), Fintype.card_coe] using
    Nat.card_le_card_of_injective f inj

private theorem K_le_cover (h : NoTreeComponent G)
    (hd : ∀ i j, G.Adj i j → i ∈ D ∨ j ∈ D) : K G ≤ D.card := by
  obtain ⟨U, w, _, hw, eq⟩ := (K_attained h.sourceless).1
  let p := fun i ↦ if i ∈ D then (1 : ℝ) else 0
  have nonneg (i : V) : 0 ≤ p i := by unfold p; split <;> norm_num
  have hc : Fractional.Cover (marked U) p := by
    refine ⟨nonneg, ?_⟩
    intro i j e
    have hij : G.Adj i j := e.elim (fun m ↦ Outcome.scheduled m.1)
      (fun m ↦ (Outcome.scheduled m.1).symm)
    rcases hd i j hij with hi | hj
    · exact le_add_of_le_of_nonneg (ite_eq_left hi).ge (nonneg _)
    · exact le_add_of_nonneg_of_le (nonneg _) (ite_eq_left hj).ge
  rw [← eq]
  simpa [p] using Fractional.weak hw hc

private theorem matching_subgraph (hb : G.IsBipartiteWith S T)
    (hm : Matching (fun i j ↦ i ∈ S ∧ G.Adj i j) M) :
    ∃ H : G.Subgraph, H.IsMatching ∧ M.card ≤ Nat.card H.edgeSet := by
  have excl {i j k : V} (a : (i, j) ∈ M) (b : (k, i) ∈ M) : False := by
    obtain ⟨hk, e⟩ := hm.allowed _ b
    exact Set.disjoint_left.mp hb.disjoint (hm.allowed _ a).1 (hb.mem_of_mem_adj hk e)
  let H : G.Subgraph := {
    verts := {i | ∃ j, (i, j) ∈ M ∨ (j, i) ∈ M}
    Adj := fun i j ↦ (i, j) ∈ M ∨ (j, i) ∈ M
    adj_sub := fun e ↦ e.elim (fun a ↦ (hm.allowed _ a).2) (fun b ↦ (hm.allowed _ b).2.symm)
    edge_vert := fun e ↦ ⟨_, e⟩
    symm := ⟨fun _ _ e ↦ e.symm⟩ }
  have hh : H.IsMatching := by
    rintro i ⟨j, hj⟩
    refine ⟨j, hj, ?_⟩
    intro k hk
    rcases hk with a | a <;> rcases hj with b | b
    · exact congrArg Prod.snd (hm.left a b rfl)
    · exact (excl a b).elim
    · exact (excl b a).elim
    · exact congrArg Prod.fst (hm.right a b rfl)
  let f := fun p : M ↦ (⟨s(p.val.1, p.val.2), Subgraph.mem_edgeSet.mpr
    (Or.inl p.property)⟩ : H.edgeSet)
  have inj : Function.Injective f := by
    rintro ⟨⟨i, j⟩, a⟩ ⟨⟨k, l⟩, b⟩ he
    have eq : s(i, j) = s(k, l) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (excl a b).elim
  refine ⟨H, hh, ?_⟩
  simpa only [Nat.card_eq_fintype_card (α := ↥M), Fintype.card_coe] using
    Nat.card_le_card_of_injective f inj

/-- The matching formula together with a single cover of the entire schedule. -/
theorem bipartite_optima (h : NoTreeComponent G) (hb : G.IsBipartite) :
    K G = matchingNumber G ∧ ∃ D : Finset V, D.card = matchingNumber G ∧
      ∀ i j, G.Adj i j → i ∈ D ∨ j ∈ D := by
  obtain ⟨S, T, hs⟩ := hb.exists_isBipartiteWith
  obtain ⟨M, X, Y, hm, hxy, eq⟩ := konig (fun i j ↦ i ∈ S ∧ G.Adj i j)
  have hd (i j : V) (e : G.Adj i j) : i ∈ X ∪ Y ∨ j ∈ X ∪ Y := by
    rcases hs.mem_of_adj e with h₁ | h₂
    · exact (hxy i j ⟨h₁.1, e⟩).imp (mem_union_left _) (mem_union_right _)
    · exact (hxy j i ⟨h₂.2, e.symm⟩).symm.imp (mem_union_right _) (mem_union_left _)
  have le : (X ∪ Y).card ≤ M.card := (card_union_le _ _).trans_eq eq.symm
  obtain ⟨H, hh, ge⟩ := matching_subgraph hs hm
  have max : IsGreatest {n | ∃ N : G.Subgraph, N.IsMatching ∧ Nat.card N.edgeSet = n}
      M.card := by
    refine ⟨⟨H, hh, le_antisymm ((matching_le_cover hd hh).trans le) ge⟩, ?_⟩
    rintro _ ⟨N, hn, rfl⟩
    exact (matching_le_cover hd hn).trans le
  rw [matchingNumber, max.csSup_eq]
  refine ⟨?_, X ∪ Y, le_antisymm le (ge.trans (matching_le_cover hd hh)), hd⟩
  have hi : G.IsIndepSet (S.toFinset : Finset V) := by
    intro i hi j hj _ e
    exact Set.disjoint_left.mp hs.disjoint (Set.mem_toFinset.mp hj)
      (hs.mem_of_mem_adj (Set.mem_toFinset.mp hi) e)
  have hm' : Matching (fun i j ↦ i ∈ S.toFinset ∧ G.Adj i j) M := by simpa using hm
  exact le_antisymm ((K_le_cover h hd).trans (by exact_mod_cast le))
    (by simpa using matched_support_le_K h (independent_support hi) hm')

/-- On a bipartite schedule without tree components, the packing number
is exactly the maximum size of an ordinary matching. -/
theorem K_bipartite (h : NoTreeComponent G) (hb : G.IsBipartite) :
    K G = matchingNumber G :=
  (bipartite_optima h hb).1

end ScheduleCollusion
