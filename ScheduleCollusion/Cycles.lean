module

public import ScheduleCollusion.Regular
public import ScheduleCollusion.Losses
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Schedules of degree two

A sourceless outcome uses every loss exactly once. Thus every edge
is marked, and giving each edge weight one half saturates every vertex.
-/

@[expose] public section

namespace ScheduleCollusion

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- On a disjoint union of cycles, K is half the order. In particular
the pair price on the n-cycle is 1 − 2/n in both rule classes. -/
theorem K_two_regular (h : G.IsRegularOfDegree 2) :
    K G = (Fintype.card V : ℝ) / 2 := by
  have ht := no_tree_of_degree (G := G) fun i ↦ (h i).ge
  obtain ⟨T, hs⟩ := ht.sourceless
  have he : G.edgeSet.ncard = Fintype.card V := by
    have eq := G.sum_degrees_eq_twice_card_edges
    simp only [h _, sum_const, card_univ, smul_eq_mul, edgeFinset_card,
      Set.fintypeCard_eq_ncard] at eq
    omega
  have one (i : V) : (beaters T i).card = 1 := by
    have hl (j : V) (_ : j ∈ univ) : 1 ≤ (beaters T j).card :=
      Nat.pos_of_ne_zero (fun hz ↦ hs j (zero_losses.mp hz))
    by_contra hn
    have hlt := sum_lt_sum hl ⟨i, mem_univ _, lt_of_le_of_ne (hl i (mem_univ _)) (Ne.symm hn)⟩
    rw [total_losses, he, sum_const, card_univ, smul_eq_mul, mul_one] at hlt
    exact lt_irrefl _ hlt
  have hm {i j : V} (e : T.beats i j) : Mark T i j := by
    obtain ⟨x, hx⟩ := card_eq_one.mp (one j)
    have eq (k : V) (hk : T.beats k j) : k = x :=
      mem_singleton.mp (hx ▸ mem_beaters.mpr hk)
    exact ⟨e, fun k hk ↦ (eq k hk).trans (eq i e).symm⟩
  let w := fun i j ↦ if G.Adj i j then (1 / 2 : ℝ) else 0
  have row (i : V) : ∑ j, w i j = 1 := by
    have eq : univ.filter (G.Adj i) = G.neighborFinset i := by ext; simp
    unfold w
    rw [← sum_filter, eq, sum_const, card_neighborFinset_eq_degree, h i]
    norm_num
  have hw : Fractional.Matching (marked T) w := by
    refine ⟨fun _ _ ↦ by unfold w; split <;> norm_num, ?_, ?_, fun i ↦ (row i).le⟩
    · intro i j
      simp only [w, G.adj_comm i j]
    intro i j hn
    exact ite_eq_right fun e ↦ hn ((T.adj.mp e).imp hm hm)
  refine le_antisymm (K_le_half_card ht) ((K_attained ⟨T, hs⟩).2 ?_)
  exact ⟨T, w, hs, hw, by simp [Fractional.mass, row]⟩

end ScheduleCollusion
