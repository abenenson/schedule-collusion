module

public import ScheduleCollusion.Fill
public import ScheduleCollusion.Formula

/-!
# Monotone payments within the remainder

`balanced_exists` spends the entire residual budget. Below the budget, every
one-loss player gets a unit. Otherwise a cover is filled on the one-loss
set. The comparison `Balanced.throw` works for any such choices.
-/

@[expose] public section

namespace ScheduleCollusion

open Finset Bipartite
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {T U : Outcome G}
variable {X Z : Finset V} {B : ℝ} {i j : V} {p q : V → ℝ}

/-- The fixed independent set and budget for all sourceless outcomes. -/
structure Budget (G : SimpleGraph V) (X : Finset V) (B : ℝ) : Prop where
  independent : G.IsIndepSet X
  amount : B = J G - X.card
  cap : B ≤ (rest G X).card
  total : (neighbors G.Adj X).card + B = K G

/-- The packing identity gives a common budget, even for an empty remainder. -/
theorem budget_exists (h : NoTreeComponent G) : ∃ X B, Budget G X B := by
  obtain ⟨X, hx, eq, _⟩ := critical_set G
  let B := J G - X.card
  have he : ((neighbors G.Adj X).card : ℝ) + B = K G := by
    have e : (X.card : ℝ) = (neighbors G.Adj X).card + (delta G : ℝ) := by exact_mod_cast eq
    rw [K_eq_J_sub_delta h]
    unfold B
    linarith
  refine ⟨X, B, hx, rfl, ?_, he⟩
  obtain ⟨T, w, _, hw, mass⟩ := (K_attained h.sourceless).1
  obtain ⟨p, hp, hc, _⟩ := residual_cover hx T
  have hu : Units (rest G X) p := hp.mono (filter_subset _ _)
  obtain ⟨cov, cost⟩ := extend_cover hu hc
  have le := Fractional.weak hw cov
  rw [mass, cost] at le
  linarith [hu.sum_le]

/-- Payments with the required support, total, coverage and individual guarantees. -/
structure Balanced (T : Outcome G) (Z : Finset V) (B : ℝ) (p : V → ℝ) : Prop where
  units : Units Z p
  total : ∑ i, p i = B
  cover : Covers T Z p
  low_le : ∀ i ∈ low T Z, min 1 (B + 1 - (low T Z).card) ≤ p i
  high : ∀ i ∈ Z, i ∉ low T Z → p i = remainingShare B Z.card (low T Z).card

private theorem surplus (h : B ≤ Z.card) (hl : ((low T Z).card : ℝ) < B) :
    ∃ p, Balanced T Z B p := by
  let L := low T Z
  have sub : L ⊆ Z := filter_subset _ _
  let r := remainingShare B Z.card L.card
  let q := fun i ↦ if i ∈ Z \ L then r else 0
  have hu : Units (Z \ L) q := by
    constructor
    · intro i
      unfold q
      split
      · exact share_nonneg h _
      · exact le_rfl
    · intro i
      unfold q
      split
      · exact share_le_one h _
      · exact zero_le_one
    · intro i hi
      simp only [q, hi, ↓reduceIte]
  have hp := hu.pay (show Z \ L ⊆ Z from sdiff_subset) sub
  have full : ∀ i ∈ L, payOn L q i = 1 := fun i hi ↦ by simp [payOn, hi]
  refine ⟨payOn L q, hp, ?_, ?_, fun i hi ↦ (min_le_left _ _).trans_eq (full i hi).symm, ?_⟩
  · have dis : Disjoint L (Z \ L) := disjoint_left.mpr fun _ hi hj ↦ (mem_sdiff.mp hj).2 hi
    have sum : ∑ i, q i = ((Z \ L).card : ℝ) * r := by
      rw [hu.sum_eq]
      calc
        _ = ∑ _i ∈ Z \ L, r := sum_congr rfl fun i hi ↦ by simp only [q, hi, ↓reduceIte]
        _ = _ := by simp
    have card : ((Z \ L).card : ℝ) + L.card = Z.card := by
      exact_mod_cast card_sdiff_add_card_eq_card sub
    have pos : (L.card : ℝ) < B := hl
    have diff : ((Z \ L).card : ℝ) = (Z.card : ℝ) - L.card := by linarith
    rw [hu.sum_pay dis, sum, diff]
    unfold r remainingShare
    rw [ite_eq_left pos, mul_div_cancel₀ _ (by linarith : (Z.card : ℝ) - L.card ≠ 0)]
    linarith
  · intro i _ j hj hm
    exact le_add_of_nonneg_of_le (hp.nonneg i) (full j (mem_filter.mpr ⟨hj, i, hm⟩)).ge
  · intro i hi hn
    have h' : i ∉ L := hn
    simp [payOn, q, h', hi, r, L]

/-- Each outcome admits a balanced cover, with no tie-breaking assumption. -/
theorem balanced_exists (hb : Budget G X B) (T : Outcome G) :
    ∃ p, Balanced T (rest G X) B p := by
  rcases lt_or_ge (((low T (rest G X)).card : ℝ)) B with lt | le
  · exact surplus hb.cap lt
  obtain ⟨p, hp, hc, _, cost⟩ := residual_cover hb.independent T
  obtain ⟨q, hq, inc, eq⟩ := hp.fill (cost.trans_eq hb.amount.symm) le
  refine ⟨q, hq.mono (filter_subset _ _), eq, ?_, ?_, ?_⟩
  · intro i hi j hj hm
    exact (hc i hi j hj hm).trans (add_le_add (inc i) (inc j))
  · intro i hi
    apply (min_le_right _ _).trans
    rw [← eq]
    exact hq.floor hi
  · intro i _ hn
    rw [hq.off i hn]
    simp [remainingShare, not_lt.mpr le]

omit [Fintype V] in
/-- The losing endpoint cannot have just one loss after throwing a match
between sourceless outcomes. -/
theorem Flip.no_mark (h : Flip T U i j) (ht : Sourceless T) {a : V} :
    ¬ Mark U a i := by
  intro hm
  apply ht i
  intro b e
  have e' := h.keep e (.inr (Outcome.scheduled h.1).ne)
  have eq : b = j := (hm.2 b e').trans (hm.2 j h.2.1).symm
  exact T.asymm h.1 (eq ▸ e)

/-- At most the thrower can leave the one-loss set. -/
theorem Flip.low_subset (h : Flip T U i j) (hu : Sourceless U) (Z : Finset V) :
    (low T Z).erase i ⊆ low U Z := by
  intro a ha
  obtain ⟨hne, hl⟩ := mem_erase.mp ha
  obtain ⟨haz, b, hm⟩ := mem_filter.mp hl
  have hne' : a ≠ j := by
    rintro rfl
    exact h.symm.no_mark hu hm
  exact mem_filter.mpr ⟨haz, b, h.keep hm.1 (.inr hne'),
    fun c e ↦ hm.2 _ (h.symm.keep e (.inr hne))⟩

/-- A thrower's balanced payment weakly decreases between sourceless outcomes. -/
theorem Balanced.throw (hp : Balanced T Z B p) (hq : Balanced U Z B q) (hb : B ≤ Z.card)
    (hf : Flip T U i j) (ht : Sourceless T) (hu : Sourceless U) : q i ≤ p i := by
  by_cases hi : i ∈ Z
  · have hn : i ∉ low U Z := by
      intro hl
      obtain ⟨_, _, hm⟩ := mem_filter.mp hl
      exact hf.no_mark ht hm
    rw [hq.high i hi hn]
    have hc := card_le_card (hf.low_subset hu Z)
    by_cases hl : i ∈ low T Z
    · exact share_transition hb (by have := card_erase_add_one hl; omega)
        (hp.units.nonneg i) (hp.low_le i hl)
    · rw [erase_eq_of_notMem hl] at hc
      rw [hp.high i hi hl]
      exact share_anti hb hc
  · rw [hq.units.off i hi, hp.units.off i hi]

end
end ScheduleCollusion
