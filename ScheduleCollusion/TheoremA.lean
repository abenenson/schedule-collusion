module

public import ScheduleCollusion.Balance
public import ScheduleCollusion.Sources
public import ScheduleCollusion.Complete
public import ScheduleCollusion.Gap

/-!
# Optimal monotone pair rules on schedules without tree components

`alpha_cyclic` and `alpha_cyclic_monotone` give the same sharp additive
pair guarantee on every nonempty finite schedule with no tree component.
-/

@[expose] public section

namespace ScheduleCollusion

open Finset Bipartite
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private theorem paid (h : NoTreeComponent G) (hk : 0 < K G) :
    ∃ p : FreeLottery G,
      (∀ T, Sourceless T → ∀ i, p.p T i ≤ 1 / K G) ∧
      (∀ T, Sourceless T → ∀ i j, Mark T i j → 1 / K G ≤ p.p T i + p.p T j) ∧
      MonotoneRule (withSources p) := by
  obtain ⟨X, B, hb⟩ := budget_exists h
  let w := fun T ↦ (balanced_exists hb T).choose
  have hw (T) : Balanced T (rest G X) B (w T) := (balanced_exists hb T).choose_spec
  let Y := neighbors G.Adj X
  let q := fun T ↦ payOn Y (w T)
  have cov (T) : Fractional.Cover (marked T) (q T) :=
    (extend_cover (hw T).units (hw T).cover).1
  have total (T) : ∑ i, q T i = K G := by
    have eq := (extend_cover (hw T).units (hw T).cover).2
    rw [(hw T).total, hb.total] at eq
    exact eq
  let p : FreeLottery G :=
    { p := fun T i ↦ q T i / K G
      nonneg := fun T _ i ↦ div_nonneg ((cov T).nonneg i) hk.le
      sum_one := fun T _ ↦ by rw [← sum_div, total, div_self hk.ne'] }
  refine ⟨p, ?_, ?_, withSources_monotone p ?_⟩
  · intro T _ i
    apply div_le_div_of_nonneg_right _ hk.le
    exact ((hw T).units.pay (subset_univ _) (subset_univ Y)).cap i
  · intro T _ i j hm
    change 1 / K G ≤ q T i / K G + q T j / K G
    rw [← add_div]
    exact div_le_div_of_nonneg_right ((cov T).edge i j (Or.inl hm)) hk.le
  · intro T U i j hf ht hu
    apply div_le_div_of_nonneg_right _ hk.le
    change payOn Y (w U) i ≤ payOn Y (w T) i
    by_cases hi : i ∈ Y
    · simp [payOn, hi]
    · simpa only [payOn, hi, ↓reduceIte] using (hw T).throw (hw U) hb.cap hf ht hu

/-- In the packing regime the attaining rule splits uniformly at every source tie. -/
theorem uniform_upper (h : NoTreeComponent G) (hk : 2 ≤ K G) :
    ∃ p : FreeLottery G, MonotoneRule (withSources p) ∧
      Gain (withSources p) 2 (1 - 1 / K G) := by
  have pos : 0 < K G := by linarith
  have half := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hk
  obtain ⟨p, cap, cover, mono⟩ := paid h pos
  let r := withSources p
  refine ⟨p, mono, (pairGain_iff r _).mp ⟨by linarith, ?_⟩⟩
  intro T U i j hf
  have ne := (Outcome.scheduled hf.1).ne
  by_cases ht : Sourceless T
  · have lo : r.p T i = p.p T i := withSources_free p ht i
    have lo' : r.p T j = p.p T j := withSources_free p ht j
    by_cases hu : Sourceless U
    · have hi := mono T U i j hf
      have hj : r.p U j ≤ 1 / K G := (withSources_free p hu j).trans_le (cap U hu j)
      change r.p U i ≤ r.p T i at hi
      linarith [r.nonneg T j]
    · have low := cover T ht i j (hf.unique ht hu).2
      linarith [r.pair_le_one U ne]
  · by_cases hu : Sourceless U
    · have one : r.p T i = 1 := withSources_consistent p T i (hf.symm.unique hu ht).1
      linarith [r.nonneg T j, r.pair_le_one U ne]
    · exact (withSources_pair p hf ht hu).trans (by linarith)

/-- In the packing regime K ≥ 2 the balanced cover attains the pair bound. -/
theorem monotone_upper (h : NoTreeComponent G) (hk : 2 ≤ K G) :
    1 - 1 / K G ∈ monotoneBounds G 2 := by
  obtain ⟨p, hm, hg⟩ := uniform_upper h hk
  exact ⟨withSources p, withSources_consistent p, hm, hg⟩

variable [Nonempty V]

/-- A nonempty schedule with no tree component has at least three players. -/
theorem NoTreeComponent.three_le (h : NoTreeComponent G) : 3 ≤ Fintype.card V := by
  obtain ⟨T, ht⟩ := h.sourceless
  obtain ⟨i⟩ := ‹Nonempty V›
  have beat (i : V) : ∃ j, T.beats j i := by
    by_contra! hn
    exact ht i hn
  obtain ⟨j, hj⟩ := beat i
  obtain ⟨k, hk⟩ := beat j
  have ne : i ≠ k := by
    rintro rfl
    exact T.asymm hj hk
  have hn : i ∉ ({j, k} : Finset V) := by simp [(Outcome.scheduled hj).ne', ne]
  have size := card_le_univ ({i, j, k} : Finset V)
  rwa [card_insert_of_notMem hn, card_pair (Outcome.scheduled hk).ne'] at size

/-- A monotone witness works against every pair, including on the complete schedule. -/
theorem cyclic_upper (h : NoTreeComponent G) : 1 - 1 / K G ∈ monotoneBounds G 2 := by
  by_cases he : G = ⊤
  · subst G
    rw [K_complete h.three_le, show (1 : ℝ) - 1 / (3 / 2) = 1 / 3 by norm_num]
    exact complete_upper
  · exact monotone_upper h (two_le_K h he)

/-- On a nonempty schedule without tree components the least attainable
gain bound for coalitions of at most two players is one minus the reciprocal of K. -/
theorem alpha_cyclic (h : NoTreeComponent G) :
    IsLeast (bounds G 2) (1 - 1 / K G) := by
  obtain ⟨r, hc, _, hg⟩ := cyclic_upper h
  refine ⟨⟨r, hc, hg⟩, ?_⟩
  rintro a ⟨q, hq, ha⟩
  apply packing_lower hq ha h.sourceless
  by_cases he : G = ⊤
  · subst G
    rw [K_complete h.three_le]
    norm_num
  · linarith [two_le_K h he]

/-- Monotonicity costs nothing on schedules without tree components. -/
theorem alpha_cyclic_monotone (h : NoTreeComponent G) :
    IsLeast (monotoneBounds G 2) (1 - 1 / K G) := by
  refine ⟨cyclic_upper h, ?_⟩
  rintro a ⟨r, hc, _, hg⟩
  exact (alpha_cyclic h).2 ⟨r, hc, hg⟩

end ScheduleCollusion
