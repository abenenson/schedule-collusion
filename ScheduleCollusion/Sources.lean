module

public import ScheduleCollusion.Marks
public import Mathlib.Algebra.BigOperators.Field

/-!
# Uniform selection among sources

`withSources` completes any lottery specified on sourceless outcomes.
When a reversal creates the first source, it must be at the improved endpoint
and the reversed match was marked there. If both outcomes have sources, the
pair gains at most half a unit.
-/

@[expose] public section

namespace ScheduleCollusion

open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {T U : Outcome G} {i j : V}

/-- A source after a reversal is either its new winner or was already a source. -/
theorem Flip.source (h : Flip T U i j) {a : V} (ha : IsSource U a) (hne : a ≠ j) :
    IsSource T a := by
  exact fun b hb ↦ ha b (h.keep hb (.inr hne))

/-- The only possible source when the other outcome is sourceless. -/
theorem Flip.unique (h : Flip T U i j) (ht : Sourceless T) (hu : ¬ Sourceless U) :
    UniqueSource U j ∧ Mark T i j := by
  have all (a : V) (ha : IsSource U a) : a = j := by
    by_contra hn
    exact ht _ (h.source ha hn)
  have hj : IsSource U j := by
    by_contra hn
    exact hu fun a ha ↦ hn (all a ha ▸ ha)
  refine ⟨⟨hj, all⟩, h.1, fun a he ↦ ?_⟩
  by_contra hn
  exact hj a (h.keep he (.inl hn))

/-- If a reversal produces a unique source at the new winner and the old
outcome had a source, the old winner was the unique source there. -/
theorem Flip.swap (h : Flip T U i j) (ht : ¬ Sourceless T) (hj : UniqueSource U j) :
    UniqueSource T i := by
  have all (a : V) (ha : IsSource T a) : a = i := by
    by_contra hn
    have eq := hj.2 a (h.symm.source ha hn)
    exact ha i (eq.symm ▸ h.1)
  refine ⟨?_, all⟩
  by_contra hn
  exact ht fun a ha ↦ hn (all a ha ▸ ha)

variable [Fintype V]

/-- The unbeaten players in the outcome. -/
def sources (T : Outcome G) := univ.filter (IsSource T)

/-- Draw uniformly from the sources. The value on a sourceless outcome is zero. -/
def sourceShare (T : Outcome G) (i : V) :=
  (if IsSource T i then (1 : ℝ) else 0) / (sources T).card

/-- A source receives at most half unless it is unique. -/
theorem sourceShare_le_half (h : ¬ UniqueSource T i) : sourceShare T i ≤ 1 / 2 := by
  unfold sourceShare
  split
  · rename_i hi
    have two : 2 ≤ (sources T).card := by
      by_contra! lt
      have hs := card_le_one.mp (show (sources T).card ≤ 1 by omega)
      exact h ⟨hi, fun j hj ↦ hs j (by simp [sources, hj]) i (by simp [sources, hi])⟩
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast two)
  · rw [zero_div]
    positivity

/-- A lottery for each outcome without a source. -/
structure FreeLottery (G : SimpleGraph V) where
  p : Outcome G → V → ℝ
  nonneg : ∀ T, Sourceless T → ∀ i, 0 ≤ p T i
  sum_one : ∀ T, Sourceless T → ∑ i, p T i = 1

/-- Complete a lottery by splitting equally among sources whenever present. -/
def withSources (p : FreeLottery G) : Rule G where
  p T i := if Sourceless T then p.p T i else sourceShare T i
  nonneg := by
    intro T i
    split
    · exact p.nonneg _ ‹_› _
    · unfold sourceShare
      split <;> positivity
  sum_one := by
    intro T
    by_cases h : Sourceless T
    · simpa only [h, ↓reduceIte] using p.sum_one T h
    have hp : (sources T).Nonempty := by
      by_contra hn
      exact h fun i hi ↦ hn ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    have pos : 0 < ((sources T).card : ℝ) := by exact_mod_cast card_pos.mpr hp
    simp only [h, ↓reduceIte, sourceShare, ← sum_div, sum_boole]
    exact div_self pos.ne'

/-- An individual probability is at most one. -/
theorem Rule.le_one (r : Rule G) (T : Outcome G) (i : V) : r.p T i ≤ 1 := by
  exact (single_le_sum (fun j _ ↦ r.nonneg T j) (mem_univ i)).trans_eq (r.sum_one T)

/-- The joint probability of a pair is at most one. -/
theorem Rule.pair_le_one (r : Rule G) (T : Outcome G) (ne : i ≠ j) :
    r.p T i + r.p T j ≤ 1 := by
  rw [← sum_pair ne, ← r.sum_one T]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ ↦ r.nonneg T a)

variable (p : FreeLottery G)

/-- The supplied lottery is used on the sourceless domain. -/
theorem withSources_free (h : Sourceless T) (i : V) :
    (withSources p).p T i = p.p T i := by
  exact ite_eq_left h

/-- An already beaten player receives nothing in the presence of a source. -/
theorem withSources_zero (h : ¬ Sourceless T) (e : T.beats i j) :
    (withSources p).p T j = 0 := by
  have hn : ¬ IsSource T j := fun hj ↦ hj i e
  simp [withSources, h, sourceShare, hn]

/-- The unique-source requirement holds regardless of the supplied lottery. -/
theorem withSources_consistent : SourceConsistent (withSources p) := by
  intro T i hi
  have hn : ¬ Sourceless T := fun h ↦ h i hi.1
  have eq : sources T = {i} :=
    eq_singleton_iff_unique_mem.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, hi.1⟩, fun j hj ↦ hi.2 j (mem_filter.mp hj).2⟩
  simp [withSources, hn, sourceShare, hi.1, eq]

/-- Monotonicity on the sourceless domain extends across the boundary. -/
theorem withSources_monotone
    (hp : ∀ T U i j, Flip T U i j → Sourceless T → Sourceless U → p.p U i ≤ p.p T i) :
    MonotoneRule (withSources p) := by
  intro T U i j hf
  by_cases hu : Sourceless U
  · by_cases ht : Sourceless T
    · rw [withSources_free p ht, withSources_free p hu]
      exact hp T U i j hf ht hu
    · rw [withSources_consistent p T i (hf.symm.unique hu ht).1]
      exact (withSources p).le_one _ _
  · rw [withSources_zero p hu hf.2.1]
    exact (withSources p).nonneg _ _

/-- When both outcomes have sources, a pair gains at most one half. -/
theorem withSources_pair (hf : Flip T U i j) (ht : ¬ Sourceless T) (hu : ¬ Sourceless U) :
    (withSources p).p U i + (withSources p).p U j ≤
      (withSources p).p T i + (withSources p).p T j + 1 / 2 := by
  rw [withSources_zero p hu hf.2.1, withSources_zero p ht hf.1, zero_add, add_zero]
  by_cases hj : UniqueSource U j
  · rw [withSources_consistent p U j hj, withSources_consistent p T i (hf.swap ht hj)]
    norm_num
  · have h : (withSources p).p U j = sourceShare U j := ite_eq_right hu
    rw [h]
    exact (sourceShare_le_half hj).trans (le_add_of_nonneg_left ((withSources p).nonneg T i))

end
end ScheduleCollusion
