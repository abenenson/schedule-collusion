module

public import ScheduleCollusion.Strip
public import ScheduleCollusion.SupportLower

/-!
# The orientation-free packing formula

A critical independent set X contributes its neighbourhood Y to every cover.
On the remaining set Z, `residual_cover` pays only players with one loss in
the full outcome. Its cost is bounded by J minus the size of X, giving
`K_eq_J_sub_delta`.
-/

@[expose] public section

namespace ScheduleCollusion

open Finset Bipartite
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {T : Outcome G} {X Z : Finset V}

/-- One-loss players in Z, counting all opponents. -/
def low (T : Outcome G) (Z : Finset V) := Z.filter fun i ↦ ∃ j, Mark T j i

/-- One-loss heads whose unique beater is in Z but outside the one-loss set. -/
def forced (T : Outcome G) (Z : Finset V) :=
  (low T Z).filter fun i ↦ ∃ j ∈ Z, j ∉ low T Z ∧ Mark T j i

/-- Every internal mark either meets a forced head or lies inside the residual set. -/
theorem residual_mark {i j : V} (hi : i ∈ Z) (hj : j ∈ Z) (hm : Mark T i j) :
    i ∈ forced T Z ∨ j ∈ forced T Z ∨
      (i ∈ low T Z \ forced T Z ∧ j ∈ low T Z \ forced T Z) := by
  have hl : j ∈ low T Z := mem_filter.mpr ⟨hj, i, hm⟩
  by_cases hi' : i ∈ forced T Z
  · exact .inl hi'
  by_cases hj' : j ∈ forced T Z
  · exact .inr (.inl hj')
  have hk : i ∈ low T Z := by
    by_contra hn
    exact hj' (mem_filter.mpr ⟨hl, i, hi, hn, hm⟩)
  exact .inr (.inr ⟨mem_sdiff.mpr ⟨hk, hi'⟩, mem_sdiff.mpr ⟨hl, hj'⟩⟩)

/-- A cover supported on one-loss players, with an induced support certifying its cost. -/
theorem low_cover (T : Outcome G) (Z : Finset V) :
    ∃ I C p, Selection T Z I C ∧ Units (low T Z) p ∧ Covers T Z p ∧
      (∀ i ∈ forced T Z, p i = 1) ∧ ∑ i, p i = score I C := by
  let L := low T Z
  let R := forced T Z
  have hl : L ⊆ Z := filter_subset _ _
  have hr : R ⊆ L := filter_subset _ _
  have hd : L \ R ⊆ L := sdiff_subset
  have dis : Disjoint R (L \ R) := disjoint_left.mpr fun _ h₁ h₂ ↦ (mem_sdiff.mp h₂).2 h₁
  obtain ⟨I, C, p, hs, hp, hc, eq⟩ := strip T (L \ R)
  obtain ⟨sel, score⟩ := hs.add_heads (hd.trans hl) (hr.trans hl) dis (by
    intro i hi
    obtain ⟨j, hj, hn, hm⟩ := (mem_filter.mp hi).2
    exact ⟨j, hj, fun e ↦ hn (union_subset hr hd e), hm⟩)
  have hu := hp.pay hd hr
  have full : ∀ i ∈ R, payOn R p i = 1 := fun i hi ↦ by simp [payOn, hi]
  refine ⟨R ∪ I, C, payOn R p, sel, hu, ?_, full, ?_⟩
  · intro i hi j hj hm
    rcases residual_mark hi hj hm with a | b | ⟨a, b⟩
    · exact le_add_of_le_of_nonneg (full _ a).ge (hu.nonneg j)
    · exact le_add_of_nonneg_of_le (hu.nonneg i) (full _ b).ge
    · exact (hc i a j b hm).trans (add_le_add (hp.le_pay _ _) (hp.le_pay _ _))
  · rw [hp.sum_pay dis, eq, score]

/-- Remove an independent set and its neighbourhood. -/
def rest (G : SimpleGraph V) (X : Finset V) := (X ∪ neighbors G.Adj X)ᶜ

/-- The induced score bounds the cost of covering residual marks on one-loss players. -/
theorem residual_cover (h : G.IsIndepSet X) (T : Outcome G) :
    ∃ p, Units (low T (rest G X)) p ∧ Covers T (rest G X) p ∧
      (∀ i ∈ forced T (rest G X), p i = 1) ∧ ∑ i, p i ≤ J G - X.card := by
  obtain ⟨I, C, p, hs, hp, hc, hf, cost⟩ := low_cover T (rest G X)
  have hd : Disjoint X (I ∪ C) := by
    refine disjoint_left.mpr fun i hi hj ↦ ?_
    exact mem_compl.mp (hs.sub hj) (mem_union_left _ hi)
  have sep : Separated G X (I ∪ C) := by
    intro i hi j hj e
    exact mem_compl.mp (hs.sub hj) (mem_union_right _ (mem_neighbors.mpr ⟨i, hi, e⟩))
  have le := support_le_J (hs.toSupport.add hd h sep)
  rw [score, card_union_of_disjoint (hd.mono_right subset_union_left), Nat.cast_add] at le
  refine ⟨p, hp, hc, hf, ?_⟩
  rw [cost, score]
  linarith

/-- Paying the neighbours one and zero on X completes any residual cover. -/
theorem extend_cover {X : Finset V} {p : V → ℝ} (hp : Units (rest G X) p)
    (hc : Covers T (rest G X) p) :
    Fractional.Cover (marked T) (payOn (neighbors G.Adj X) p) ∧
      ∑ i, payOn (neighbors G.Adj X) p i = ((neighbors G.Adj X).card : ℝ) + ∑ i, p i := by
  let Y := neighbors G.Adj X
  have nonneg (i : V) : 0 ≤ payOn Y p i := (hp.nonneg i).trans (hp.le_pay _ _)
  have pair (i j : V) (e : Mark T i j) : 1 ≤ payOn Y p i + payOn Y p j := by
    by_cases hi : i ∈ Y
    · exact le_add_of_le_of_nonneg (by simp [payOn, hi]) (nonneg j)
    by_cases hj : j ∈ Y
    · exact le_add_of_nonneg_of_le (nonneg i) (by simp [payOn, hj])
    have adj := Outcome.scheduled e.1
    have inZ (i j : V) (hi : i ∉ Y) (hj : j ∉ Y) (a : G.Adj i j) : i ∈ rest G X := by
      apply mem_compl.mpr
      intro h
      exact (mem_union.mp h).elim (fun h ↦ hj (mem_neighbors.mpr ⟨i, h, a⟩)) hi
    exact (hc i (inZ i j hi hj adj) j (inZ j i hj hi adj.symm) e).trans
      (add_le_add (hp.le_pay _ _) (hp.le_pay _ _))
  refine ⟨⟨nonneg, fun i j h ↦ ?_⟩, hp.sum_pay ?_⟩
  · exact h.elim (pair i j) (fun e ↦ (pair j i e).trans_eq (add_comm _ _))
  · exact disjoint_left.mpr fun _ hi hj ↦ mem_compl.mp hj (mem_union_right _ hi)

/-- A maximum marked packing equals the maximum induced isolate-and-odd-cycle score
minus the independent-set deficiency, on schedules without a tree component. -/
theorem K_eq_J_sub_delta (h : NoTreeComponent G) : K G = J G - delta G := by
  refine le_antisymm ?_ (J_sub_delta_le_K h)
  obtain ⟨X, hx, eq, _⟩ := critical_set G
  obtain ⟨T, w, _, hw, mass⟩ := (K_attained h.sourceless).1
  obtain ⟨p, hp, hc, _, cost⟩ := residual_cover hx T
  obtain ⟨cover, total⟩ := extend_cover (hp.mono (filter_subset _ _)) hc
  have le := Fractional.weak hw cover
  rw [mass, total] at le
  have he : (X.card : ℝ) = (neighbors G.Adj X).card + (delta G : ℝ) := by exact_mod_cast eq
  linarith

end
end ScheduleCollusion
