module

public import ScheduleCollusion.Sandwich
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Regular schedules

Double counting gives zero independent-set deficiency in positive degree.
From degree two on, `K_regular` therefore identifies the packing with J.
-/

@[expose] public section

namespace ScheduleCollusion

open Finset Bipartite SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- Minimum degree at least two rules out a tree in every component. -/
theorem no_tree_of_degree (h : ∀ i, 2 ≤ G.degree i) : NoTreeComponent G := by
  intro c ht
  change (G.induce c.supp).IsTree at ht
  have bound (v : c.supp) : 2 ≤ (G.induce c.supp).degree v := by
    have he := degree_induce_of_neighborSet_subset (G := G) (s := c.supp) (v := v)
      (fun _ e ↦ c.mem_supp_of_adj_mem_supp v.property e)
    exact (h v.val).trans_eq he.symm
  obtain ⟨v⟩ := ht.connected.nonempty
  have : Nontrivial c.supp := Fintype.one_lt_card_iff_nontrivial.mp
    (lt_trans (show 1 < 2 by decide) ((bound v).trans_lt (degree_lt_card_verts v)))
  obtain ⟨i, hi⟩ := ht.exists_vert_degree_one_of_nontrivial
  exact (by decide : ¬ 2 ≤ 1) ((bound i).trans_eq hi)

/-- A positive regular degree makes the neighbourhood of each independent set
at least as large as the set itself. -/
theorem delta_regular (hd : 0 < d) (hr : G.IsRegularOfDegree d) : delta G = 0 := by
  obtain ⟨X, _, eq, _⟩ := critical_set G
  have le : X.card * d ≤ (neighbors G.Adj X).card * d := by
    apply card_mul_le_card_mul G.Adj
    · intro i hi
      rw [← hr i, ← card_neighborFinset_eq_degree]
      apply card_le_card
      intro j hj
      have e := (G.mem_neighborFinset i j).mp hj
      exact (mem_bipartiteAbove _).mpr ⟨mem_neighbors.mpr ⟨i, hi, e⟩, e⟩
    · intro j _
      rw [← hr j, ← card_neighborFinset_eq_degree]
      exact card_le_card fun i hi ↦ (G.mem_neighborFinset j i).mpr
        ((mem_bipartiteBelow _).mp hi).2.symm
  have := Nat.le_of_mul_le_mul_right le hd
  omega

/-- The closed neighbourhoods of a maximum independent set cover the field. -/
theorem regular_independent (hr : G.IsRegularOfDegree d) :
    Fintype.card V ≤ G.indepNum * (d + 1) := by
  obtain ⟨A, ha⟩ := G.exists_isNIndepSet_indepNum
  let R := fun i j ↦ i = j ∨ G.Adj i j
  have le : (univ : Finset V).card * 1 ≤ A.card * (d + 1) := by
    apply card_mul_le_card_mul R
    · intro i _
      apply card_pos.mpr
      by_contra hn
      have ni (j : V) (hj : j ∈ A) : ¬ R i j :=
        fun h ↦ hn ⟨j, (mem_bipartiteAbove _).mpr ⟨hj, h⟩⟩
      have hi : i ∉ A := fun h ↦ ni i h (.inl rfl)
      have ind : G.IsIndepSet (insert i A : Finset V) := by
        intro x hx y hy ne e
        rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
        · exact ne rfl
        · exact ni _ hy' (.inr e)
        · exact ni _ hx' (.inr e.symm)
        · exact ha.isIndepSet hx' hy' ne e
      have bound := ind.card_le_indepNum
      rw [card_insert_of_notMem hi, ha.card_eq] at bound
      omega
    · intro j _
      have sub : bipartiteBelow R univ j ⊆ insert j (G.neighborFinset j) := by
        intro i hi
        rcases ((mem_bipartiteBelow _).mp hi).2 with rfl | e
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem ((G.mem_neighborFinset j i).mpr e.symm)
      refine (card_le_card sub).trans ((card_insert_le _ _).trans ?_)
      rw [card_neighborFinset_eq_degree, hr j]
  simpa [ha.card_eq] using le

/-- Degree at least two forces a cycle in every component, so the formula
applies without a separate component hypothesis. -/
theorem K_regular (hd : 2 ≤ d) (hr : G.IsRegularOfDegree d) :
    K G = J G := by
  have h := no_tree_of_degree (G := G) fun i ↦ hd.trans_eq (hr i).symm
  rw [K_eq_J_sub_delta h, delta_regular (by omega : 0 < d) hr, Nat.cast_zero, sub_zero]

/-- The greedy scale lower bounds the packing on regular schedules. -/
theorem regular_lower (hd : 2 ≤ d) (hr : G.IsRegularOfDegree d) :
    (Fintype.card V : ℝ) / (d + 1) ≤ K G := by
  rw [K_regular hd hr]
  apply le_trans _ (J_sandwich G).1
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast regular_independent hr

end ScheduleCollusion
