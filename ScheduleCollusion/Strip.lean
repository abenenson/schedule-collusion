module

public import ScheduleCollusion.Selection

/-!
# Covering a marked pseudoforest

`strip` pays a neighbour of a leaf and records the leaf as an isolate in a
support of the same score. If every vertex has an outgoing mark, the
indegree bound turns the outgoing map into a permutation of the domain.
-/

@[expose] public section

namespace ScheduleCollusion

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {T : Outcome G} {S : Finset V}

/-- Internal marks of S are covered by the payments p. -/
def Covers (T : Outcome G) (S : Finset V) (p : V → ℝ) :=
  ∀ i ∈ S, ∀ j ∈ S, Mark T i j → 1 ≤ p i + p j

/-- In a residual problem the budget equals the score of a selection of heads. -/
def Stripped (T : Outcome G) (S : Finset V) : Prop :=
  ∃ I C p, Selection T S I C ∧ Units S p ∧ Covers T S p ∧ ∑ i, p i = score I C

private theorem all_outgoing (h : ∀ i ∈ S, ∃ j ∈ S, Mark T i j) : Stripped T S := by
  have choose (i : V) : ∃ j, i ∈ S → j ∈ S ∧ Mark T i j := by
    by_cases hi : i ∈ S
    · obtain ⟨j, hj, e⟩ := h i hi
      exact ⟨j, fun _ ↦ ⟨hj, e⟩⟩
    · exact ⟨i, fun h ↦ (hi h).elim⟩
  let f := fun i ↦ (choose i).choose
  have hf (i : V) (hi : i ∈ S) : f i ∈ S ∧ Mark T i (f i) := (choose i).choose_spec hi
  have inj : Set.InjOn f (S : Set V) := by
    intro i hi j hj eq
    exact (hf j hj).2.2 i (eq ▸ (hf i hi).2.1)
  have sur : S.image f = S := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun i hi ↦ (hf i hi).1) (card_image_of_injOn inj).ge
  have beat (j : V) (hj : j ∈ S) : ∃ i ∈ S, f i = j ∧ Mark T i j := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (show j ∈ S.image f from sur.symm ▸ hj)
    exact ⟨i, hi, rfl, (hf i hi).2⟩
  have succ (i j : V) (hj : j ∈ S) (e : T.beats i j) : f i = j := by
    obtain ⟨a, _, ha, hm⟩ := beat j hj
    exact (congrArg f (hm.2 i e)).trans ha
  have cyc : Cycles G S f := by
    refine ⟨fun i hi ↦ (hf i hi).1, inj, fun i hi ↦ Outcome.scheduled (hf i hi).2.1, ?_, ?_⟩
    · intro i hi he
      have e := (hf (f i) (hf i hi).1).2.1
      rw [he] at e
      exact T.asymm (hf i hi).2.1 e
    · intro i hi j hj e
      exact (T.adj.mp e).imp (succ i j hj) (succ j i hi)
  let p := fun i ↦ (if i ∈ S then (1 : ℝ) else 0) / 2
  refine ⟨∅, S, p, ⟨⟨by simp, ?_, ?_, f, cyc⟩, by simp, ?_⟩, ?_, ?_, ?_⟩
  · simp [SimpleGraph.IsIndepSet]
  · simp [Separated]
  · intro i hi
    rw [empty_union] at hi
    obtain ⟨a, ha, _, hm⟩ := beat i hi
    exact ⟨a, ha, hm⟩
  · constructor
    · intro i
      unfold p
      split <;> norm_num
    · intro i
      unfold p
      split <;> norm_num
    · intro i hi
      simp [p, hi]
  · intro i hi j hj _
    norm_num [p, hi, hj]
  · simp [p, ← sum_div, score]

/-- Strip a leaf together with its neighbour, or an isolate alone. In the terminal
case pay half to every vertex on the remaining directed cycles. -/
theorem strip (T : Outcome G) (S : Finset V) : Stripped T S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hall : ∀ i ∈ S, ∃ j ∈ S, Mark T i j
    · exact all_outgoing hall
    push Not at hall
    obtain ⟨x, hx, leaf⟩ := hall
    by_cases hin : ∃ y ∈ S, Mark T y x
    · obtain ⟨y, hy, hm⟩ := hin
      let D := (S.erase x).erase y
      have sub : D ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
      have dis : Disjoint {x} D := by simp [D]
      have dis' : Disjoint {y} D := by simp [D]
      have lt : D ⊂ S := ⟨sub, fun le ↦ disjoint_left.mp dis (mem_singleton_self _) (le hx)⟩
      obtain ⟨I, C, p, hs, hp, hc, eq⟩ := ih D lt
      have hsx : ({x} : Finset V) ⊆ S := singleton_subset_iff.mpr hx
      have hsy : ({y} : Finset V) ⊆ S := singleton_subset_iff.mpr hy
      have yn : y ∉ ({x} : Finset V) ∪ D := by simp [D, (Outcome.scheduled hm.1).ne]
      obtain ⟨sel, score⟩ := hs.add_heads sub hsx dis (by
        intro i hi
        obtain rfl := mem_singleton.mp hi
        exact ⟨y, hy, yn, hm⟩)
      have hu := hp.pay sub hsy
      refine ⟨{x} ∪ I, C, payOn {y} p, sel, hu, ?_, ?_⟩
      · intro i hi j hj h
        by_cases e : i = y
        · subst i
          exact le_add_of_le_of_nonneg (by simp [payOn]) (hu.nonneg j)
        by_cases e' : j = y
        · subst j
          exact le_add_of_nonneg_of_le (hu.nonneg i) (by simp [payOn])
        have ix : i ≠ x := fun he ↦ leaf j hj (he ▸ h)
        have jx : j ≠ x := fun he ↦ e (hm.2 i (he ▸ h.1))
        exact (hc i (by simp [D, hi, e, ix]) j (by simp [D, hj, e', jx]) h).trans
          (add_le_add (hp.le_pay _ _) (hp.le_pay _ _))
      · rw [hp.sum_pay dis', eq, score, card_singleton, card_singleton]
    · obtain ⟨I, C, p, hs, hp, hc, eq⟩ := ih _ (erase_ssubset hx)
      refine ⟨I, C, p, hs.mono (erase_subset _ _), hp.mono (erase_subset _ _), ?_, eq⟩
      intro i hi j hj h
      have ix : i ≠ x := fun he ↦ leaf j hj (he ▸ h)
      have jx : j ≠ x := fun he ↦ hin ⟨i, hi, he ▸ h⟩
      exact hc _ (mem_erase.mpr ⟨ix, hi⟩) _ (mem_erase.mpr ⟨jx, hj⟩) h

end ScheduleCollusion
