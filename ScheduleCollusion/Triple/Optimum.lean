module

public import ScheduleCollusion.Triple.Rule
public import ScheduleCollusion.Triple.Lower

/-!
# The tree triple law

The thrower either becomes high, receiving nothing, or moves from zero
to one loss. In the latter case the low count cannot decrease and the
source count drops by at most one.
-/

@[expose] public section

namespace ScheduleCollusion

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

namespace Triple

private theorem loses_source {n s l s' l' : ℕ} (hn : 5 ≤ n)
    (ha : Tally n (n - 1) s l) (hb : Tally n (n - 1) s' l')
    (hs : s' ≤ s) (hd : s ≤ s' + 1) (hl : l ≤ l') :
    units n s' l' 0 1 ≤ units n s l 1 1 := by
  obtain ⟨hi, hj, hk, he⟩ := ha
  have h₀ : 1 ≤ s' := by have := hb.low; have := hb.losses; omega
  have h₅ : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hp := budget_pos hn
  simp only [units, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, zero_add]
  split_ifs with h₁ h₂ h₃ h₄ <;> try omega
  · exact hp.le
  · linarith
  · linarith
  · have : (l : ℝ) + 1 ≤ n := by exact_mod_cast (show l + 1 ≤ n by omega)
    rw [le_div_iff₀ hpos, budget]
    linarith
  · exact div_le_div_of_nonneg_left hp.le hpos (by exact_mod_cast hl)

theorem monotone {c : G.ConnectedComponent} (ht : c.toSimpleGraph.IsTree)
    (hn : 5 ≤ Fintype.card V) : MonotoneRule (lottery ht hn) := by
  intro T U i j hf
  change pay (loss c U) i / _ ≤ pay (loss c T) i / _
  rw [div_le_div_iff_of_pos_right (budget_pos hn)]
  have ne := (Outcome.scheduled hf.1).ne
  have h := hf.internal (S := {i, j}) (by simp) (by simp)
  by_cases hi : i ∈ c.supp
  · obtain ⟨h₁, h₂⟩ := loss_move hf hi
    by_cases hz : loss c T i = 0
    · have hu : loss c U i = 1 := by omega
      have out (p : ℕ → ℕ) :
          ∑ a ∈ ({i, j} : Finset V)ᶜ, p (loss c U a) =
          ∑ a ∈ ({i, j} : Finset V)ᶜ, p (loss c T a) := by
        apply sum_congr rfl
        intro a ha
        exact congrArg p (loss_outside c h (mem_compl.mp ha)).symm
      have ws : wins (loss c U) univ ≤ wins (loss c T) univ ∧
          wins (loss c T) univ ≤ wins (loss c U) univ + 1 := by
        have eq (A : Outcome G) : wins (loss c A) univ =
            (∑ a ∈ ({i, j} : Finset V)ᶜ, win (loss c A a)) +
              (win (loss c A i) + win (loss c A j)) := by
          rw [wins, ← sum_compl_add_sum {i, j}, sum_pair ne]
        rw [eq T, eq U, out win, hz, hu, h₂]
        simp only [win]
        split_ifs <;> omega
      have ls : lows (loss c T) univ ≤ lows (loss c U) univ := by
        apply sum_le_sum
        intro a _
        by_cases ha : a ∈ ({i, j} : Finset V)
        · rcases mem_insert.mp ha with rfl | ha
          · rw [hz, hu]; decide
          obtain rfl := mem_singleton.mp ha
          rw [h₂]
          unfold mild
          split_ifs <;> omega
        · rw [loss_outside c h ha]
      rw [pay, pay, hu, hz]
      exact loses_source hn (whole ht T) (whole ht U) ws.1 ws.2 ls
    · have e : pay (loss c U) i = 0 := by
        have gt : 1 < loss c U i := by omega
        simp [pay, units, mild, win, not_le.mpr gt, show loss c U i ≠ 0 by omega]
      rw [e]
      rw [← div_le_div_iff_of_pos_right (budget_pos hn), zero_div]
      exact (lottery ht hn).nonneg T i
  · have hj := mt (c.mem_supp_congr_adj (Outcome.scheduled hf.1)).mpr hi
    have eq : loss c T = loss c U := by
      funext a
      by_cases ha : a ∈ ({i, j} : Finset V)
      · simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl <;> simp [loss, hi, hj]
      · exact loss_outside c h ha
    rw [eq]

end Triple

/-- With exactly one tree component, of size at least three, and at least five
players in total, the least triple gain is (n − 3)/(3n − 11). Other tree
components are excluded. The count n includes all players on cyclic components. -/
theorem alpha_tree_triples (h : SoleTree G) (hn : 5 ≤ Fintype.card V) :
    IsLeast (bounds G 3) (triplePrice (Fintype.card V)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨_, ht, _, _⟩ := h
    exact ⟨Triple.lottery ht hn, Triple.consistent ht hn, Triple.gain ht hn⟩
  · rintro _ ⟨_, hc, hg⟩
    exact Triple.lower h hn hc hg

/-- The same price is attained monotonically. There are no other tree components,
and n counts all players, including those on cyclic components. -/
theorem alpha_tree_triples_monotone (h : SoleTree G) (hn : 5 ≤ Fintype.card V) :
    IsLeast (monotoneBounds G 3) (triplePrice (Fintype.card V)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨_, ht, _, _⟩ := h
    exact ⟨Triple.lottery ht hn, Triple.consistent ht hn, Triple.monotone ht hn, Triple.gain ht hn⟩
  · rintro _ ⟨r, hc, _, hg⟩
    exact (alpha_tree_triples h hn).2 ⟨r, hc, hg⟩

end ScheduleCollusion
