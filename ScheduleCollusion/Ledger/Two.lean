module

public import ScheduleCollusion.Ledger.Model
public import ScheduleCollusion.Packing

/-!
# The two-player ledger

On sourceless outcomes the eligible closed beater sets at size two are
exactly the marked edges. At k = 2 the general sufficiency condition starts
at K ≥ 3. Theorems `alpha_cyclic` and `alpha_cyclic_monotone` cover
the entire domain without tree components.
-/

@[expose] public section

namespace ScheduleCollusion

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {T : Outcome G} {i j : V}

theorem closedBeaters_card (T : Outcome G) (i : V) :
    (closedBeaters T i).card = (beaters T i).card + 1 := by
  exact card_insert_of_notMem (fun h ↦ T.asymm (mem_beaters.mp h) (mem_beaters.mp h))

theorem Mark.closed (h : Mark T i j) : closedBeaters T j = {j, i} := by
  have eq : beaters T j = {i} := eq_singleton_iff_unique_mem.mpr
    ⟨mem_beaters.mpr h.1, fun a ha ↦ h.2 _ (mem_beaters.mp ha)⟩
  rw [closedBeaters, eq]

theorem ledger_two_cover (ht : Sourceless T) (p : V → ℝ) :
    Hypergraph.Cover (ledger T 2) p ↔ Fractional.Cover (marked T) p := by
  constructor
  · intro h
    have aux (a b : V) (hm : Mark T a b) : 1 ≤ p a + p b := by
      have ne := (Outcome.scheduled hm.1).ne'
      have hs : (closedBeaters T b).card ≤ 2 := by rw [hm.closed, card_pair ne]
      have e := h.edge ⟨b, hs⟩
      change 1 ≤ ∑ j ∈ closedBeaters T b, p j at e
      rwa [hm.closed, sum_pair ne, add_comm] at e
    exact ⟨h.nonneg, fun a b e ↦ e.elim (aux a b)
      (fun hm ↦ (aux b a hm).trans_eq (add_comm _ _))⟩
  · intro h
    refine ⟨h.nonneg, ?_⟩
    rintro ⟨j, hj⟩
    rw [closedBeaters_card] at hj
    have hn : (beaters T j).card ≠ 0 := fun e ↦ ht j (zero_losses.mp e)
    obtain ⟨i, hi⟩ := card_eq_one.mp (show (beaters T j).card = 1 by omega)
    obtain ⟨e, he⟩ := eq_singleton_iff_unique_mem.mp hi
    have hm : Mark T i j := ⟨mem_beaters.mp e, fun a ha ↦ he _ (mem_beaters.mpr ha)⟩
    change 1 ≤ ∑ i ∈ closedBeaters T j, p i
    rw [hm.closed, sum_pair (Outcome.scheduled hm.1).ne']
    exact h.edge _ _ (.inr hm)

/-- The ledger at coalition size two is exactly the marked-edge packing number. -/
theorem Kk_two (G : SimpleGraph V) : Kk G 2 = K G := by
  by_cases hs : ∃ T : Outcome G, Sourceless T
  · obtain ⟨T, w, ht, hw, eq⟩ := (K_attained hs).1
    obtain ⟨p, hp, le⟩ := ledger_cover ht 2
    apply le_antisymm
    · rcases (ledger_attained G 2).1 with h | ⟨U, q, hu, hq, eq'⟩
      · have hn : 0 ≤ Fractional.mass w :=
          div_nonneg (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ hw.nonneg i j) (by norm_num)
        exact h.trans_le (hn.trans_eq eq)
      obtain ⟨v, x, hv, hx, _, _, e⟩ := Fractional.duality (marked U)
      rw [← eq']
      exact (Hypergraph.weak hq ((ledger_two_cover hu _).mpr hx)).trans
        (e.symm.trans_le ((K_attained hs).2 ⟨U, v, hu, hv, rfl⟩))
    · rw [← eq]
      exact (Fractional.weak hw ((ledger_two_cover ht _).mp hp)).trans le
  have empty : packingValues G = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨T, _, ht, _⟩
    exact hs ⟨T, ht⟩
  rw [K, empty, Real.sSup_empty]
  rcases (ledger_attained G 2).1 with h | ⟨T, _, ht, _⟩
  · exact h
  · exact (hs ⟨T, ht⟩).elim

end ScheduleCollusion
