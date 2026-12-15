module

public import ScheduleCollusion.Formula
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Sparse induced sets

`K_le_sparse` bounds the packing by the largest vertex set spanning at most
one edge per vertex. Every internal edge uses a distinct one-loss head.
-/

@[expose] public section

namespace ScheduleCollusion

open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Maximum size of a vertex set S inducing at most q times its size many edges. -/
def sparse (G : SimpleGraph V) (q : ℕ) : ℕ :=
  sSup {n | ∃ S : Finset V, Nat.card (G.induce (S : Set V)).edgeSet ≤ q * S.card ∧ S.card = n}

/-- One-loss players span at most one edge each, even on a subset of the field. -/
theorem low_edges (T : Outcome G) (Z : Finset V) :
    Nat.card (G.induce (low T Z : Set V)).edgeSet ≤ (low T Z).card := by
  let L := low T Z
  let H := G.induce (L : Set V)
  have head (e : H.edgeSet) : ∃ j : L, ∃ i : L, T.beats i.val j.val ∧ e.val = s(i, j) := by
    obtain ⟨⟨i, j⟩, he⟩ := e
    have hij : G.Adj i.val j.val := (H.mem_edgeSet).mp he
    rcases T.adj.mp hij with h | h
    · exact ⟨j, i, h, rfl⟩
    · exact ⟨i, j, h, Sym2.eq_swap⟩
  let f := fun e ↦ (head e).choose
  have inj : Function.Injective f := by
    intro e d he
    have out (a : H.edgeSet) : ∃ i : L, T.beats i.val (f a).val ∧ a.val = s(i, f a) :=
      (head a).choose_spec
    obtain ⟨i, hi, ei⟩ := out e
    obtain ⟨j, hj, dj⟩ := out d
    rw [he] at hi ei
    have hl : (f d).val ∈ low T Z := (f d).property
    obtain ⟨_, a, hm⟩ := mem_filter.mp hl
    have eq : i = j := Subtype.ext ((hm.2 _ hi).trans (hm.2 _ hj).symm)
    exact Subtype.ext (ei.trans (by rw [eq, dj]))
  have hcard := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card (α := ↥L), Fintype.card_coe] at hcard
  exact hcard

/-- The marked packing is bounded by the largest induced set with at most
one edge per vertex. -/
theorem K_le_sparse (h : NoTreeComponent G) : K G ≤ sparse G 1 := by
  obtain ⟨T, w, _, hw, eq⟩ := (K_attained h.sourceless).1
  let L := low T univ
  let p := fun i ↦ if i ∈ L then (1 : ℝ) else 0
  have full {i j : V} (hm : Mark T i j) : p j = 1 := by
    exact ite_eq_left (mem_filter.mpr ⟨mem_univ _, i, hm⟩)
  have nn (i : V) : 0 ≤ p i := by unfold p; split <;> norm_num
  have cov : Fractional.Cover (marked T) p := by
    refine ⟨nn, ?_⟩
    intro i j e
    rcases e with hm | hm
    · exact le_add_of_nonneg_of_le (nn _) (full hm).ge
    · exact le_add_of_le_of_nonneg (full hm).ge (nn _)
  have le := Fractional.weak hw cov
  rw [eq, show ∑ i, p i = (L.card : ℝ) by simp [p]] at le
  have bound : L.card ≤ sparse G 1 := by
    apply le_csSup
    · refine ⟨Fintype.card V, ?_⟩
      rintro _ ⟨S, _, rfl⟩
      exact card_le_univ _
    · exact ⟨L, by rw [one_mul]; exact low_edges T univ, rfl⟩
  exact le.trans (by exact_mod_cast bound)

end
end ScheduleCollusion
