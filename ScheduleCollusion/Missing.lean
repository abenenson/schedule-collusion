module

public import ScheduleCollusion.Regular
public import ScheduleCollusion.Gap
public import ScheduleCollusion.Sparse

/-!
# Missing matches

If each player misses at most b opponents, a vertex of degree two in an
induced schedule limits its order to b + 3. With one missing match
a support containing an isolate has at most two vertices, and a support
consisting only of cycles has at most four.
-/

@[expose] public section

namespace ScheduleCollusion

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {b : ℕ}

private theorem order_bound [DecidableRel Gᶜ.Adj] (h : ∀ i, Gᶜ.degree i ≤ b)
    {i : V} {S A : Finset V} (ha : ∀ j ∈ S, G.Adj i j → j ∈ A) :
    S.card ≤ b + 1 + A.card := by
  have sub : S ⊆ insert i (Gᶜ.neighborFinset i) ∪ A := by
    intro j hj
    by_cases e : G.Adj i j
    · exact mem_union_right _ (ha j hj e)
    apply mem_union_left
    by_cases he : i = j
    · exact he ▸ mem_insert_self _ _
    exact mem_insert_of_mem ((Gᶜ.mem_neighborFinset _ _).mpr ((G.compl_adj _ _).mpr ⟨he, e⟩))
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
  refine (card_insert_le _ _).trans ?_
  rw [card_neighborFinset_eq_degree]
  exact Nat.succ_le_succ (h i)

/-- With at most b missed opponents per player, any set inducing at most
one edge per vertex contains at most b + 3 vertices. -/
theorem sparse_le_missing [DecidableRel Gᶜ.Adj] (h : ∀ i, Gᶜ.degree i ≤ b) :
    sparse G 1 ≤ b + 3 := by
  apply csSup_le'
  rintro _ ⟨S, he, rfl⟩
  let H := G.induce (S : Set V)
  by_cases hs : S.Nonempty
  · have hv : ∃ v : ↥(S : Set V), H.degree v ≤ 2 := by
      by_contra! hc
      have hlt := sum_lt_sum_of_nonempty (s := univ)
        (show (univ : Finset ↥(S : Set V)).Nonempty from
          ⟨⟨hs.choose, hs.choose_spec⟩, mem_univ _⟩) (fun i _ ↦ hc i)
      rw [H.sum_degrees_eq_twice_card_edges, edgeFinset_card, sum_const, card_univ,
        show Fintype.card ↥(S : Set V) = S.card by simp, smul_eq_mul] at hlt
      change Nat.card H.edgeSet ≤ _ at he
      rw [Nat.card_eq_fintype_card] at he
      omega
    obtain ⟨v, hv⟩ := hv
    let A := (H.neighborFinset v).image Subtype.val
    have ha : A.card ≤ 2 :=
      card_image_le.trans ((card_neighborFinset_eq_degree H v).le.trans hv)
    have hm (j : V) (hj : j ∈ S) (e : G.Adj v.val j) : j ∈ A :=
      mem_image.mpr ⟨⟨j, hj⟩, (H.mem_neighborFinset _ _).mpr e, rfl⟩
    have := order_bound h hm
    omega
  simp [not_nonempty_iff_eq_empty.mp hs]

private theorem dense_score [DecidableRel Gᶜ.Adj] (h : ∀ i, Gᶜ.degree i ≤ 1) :
    J G ≤ 2 := by
  obtain ⟨I, C, hs, _, eq⟩ := J_attained G
  have bound : 2 * I.card + C.card ≤ 4 := by
    by_cases hi : I.Nonempty
    · obtain ⟨i, hi⟩ := hi
      have he (j : V) (hj : j ∈ I ∪ C) (e : G.Adj i j) : j ∈ (∅ : Finset V) := by
        rcases mem_union.mp hj with hj | hj
        · exact (hs.independent hi hj e.ne e).elim
        exact (hs.separated i hi j hj e).elim
      have ho := order_bound h he
      rw [card_union_of_disjoint hs.disjoint, card_empty] at ho
      omega
    rw [not_nonempty_iff_eq_empty.mp hi, card_empty]
    by_cases hc : C.Nonempty
    · obtain ⟨i, hi⟩ := hc
      obtain ⟨f, hf⟩ := hs.cycles
      let P := C.filter (fun j ↦ f j = i)
      have hp : P.card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        obtain ⟨hx, ex⟩ := mem_filter.mp hx
        obtain ⟨hy, ey⟩ := mem_filter.mp hy
        exact hf.inj hx hy (ex.trans ey.symm)
      have hm (j : V) (hj : j ∈ C) (e : G.Adj i j) : j ∈ insert (f i) P := by
        rcases hf.induced i hi j hj e with eq | eq
        · exact mem_insert.mpr (.inl eq.symm)
        exact mem_insert_of_mem (mem_filter.mpr ⟨hj, eq⟩)
      have := order_bound h hm
      have := card_insert_le (f i) P
      omega
    simp [not_nonempty_iff_eq_empty.mp hc]
  have hr : (2 : ℝ) * I.card + C.card ≤ 4 := by exact_mod_cast bound
  rw [← eq, score]
  linarith

/-- Removing a single match in a field of at least four players leaves
no tree component and raises the packing to two, hence the pair price
to one half in both rule classes. -/
theorem K_delete_one (hn : 4 ≤ Fintype.card V) (u v : V) (hne : u ≠ v) :
    let H := (⊤ : SimpleGraph V).deleteEdges {s(u, v)}
    NoTreeComponent H ∧ K H = 2 := by
  intro H
  have h (i : V) : Hᶜ.degree i ≤ 1 := by
    rw [← card_neighborFinset_eq_degree, card_le_one]
    have eq (j : V) (hj : j ∈ Hᶜ.neighborFinset i) : s(i, j) = s(u, v) := by
      obtain ⟨ne, he⟩ := (H.compl_adj i j).mp ((Hᶜ.mem_neighborFinset _ _).mp hj)
      by_contra hn
      exact he (deleteEdges_adj.mpr ⟨(top_adj _ _).mpr ne, hn⟩)
    intro j hj k hk
    exact Sym2.eq_iff.mp ((eq j hj).trans (eq k hk).symm) |>.elim And.right
      (fun p ↦ p.2.trans p.1)
  have ht : NoTreeComponent H := by
    apply no_tree_of_degree
    intro i
    have hi := h i
    rw [degree_compl] at hi
    omega
  have ne : H ≠ ⊤ := by
    intro he
    have he' : H.Adj u v := he.symm ▸ (top_adj _ _).mpr hne
    exact (deleteEdges_adj.mp he').2 rfl
  refine ⟨ht, le_antisymm ?_ (two_le_K ht ne)⟩
  rw [K_eq_J_sub_delta ht]
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans (dense_score h)

end ScheduleCollusion
