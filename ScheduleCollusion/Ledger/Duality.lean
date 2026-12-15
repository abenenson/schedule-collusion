module

public import Mathlib.Algebra.BigOperators.Field
public import ScheduleCollusion.Ledger.Packing

/-!
# Fractional packing–cover duality for finite hypergraphs

If no cover costs at most B, separate the compact convex set of attainable
edge totals from the upper orthant with corner one. The separator is
nonnegative on coordinate vectors. Testing it on a budget concentrated
at each vertex produces a fractional packing of weight greater than B.
-/

@[expose] public section

noncomputable section
namespace ScheduleCollusion.Hypergraph

open Finset
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] {H : E → Finset V} {B : ℝ}

private def prices (V : Type*) [Fintype V] (B : ℝ) :=
  Set.Ici (0 : V → ℝ) ∩ {p | ∑ i, p i ≤ B}

private def totals (H : E → Finset V) : (V → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun p e := ∑ i ∈ H e, p i
  map_add' := by
    intro p q
    ext e
    simp [sum_add_distrib]
  map_smul' := by
    intro c p
    ext e
    simp [mul_sum]

private theorem prices_compact : IsCompact (prices V B) := by
  have hc : Continuous (fun p : V → ℝ ↦ ∑ i, p i) :=
    continuous_finsetSum _ fun i _ ↦ continuous_apply i
  apply (isCompact_Icc (a := (0 : V → ℝ)) (b := fun _ ↦ B)).of_isClosed_subset
    (isClosed_Ici.inter (isClosed_le hc continuous_const))
  rintro p ⟨hp, hs⟩
  exact ⟨hp, fun i ↦ (single_le_sum (f := p) (fun j _ ↦ hp j) (mem_univ i)).trans hs⟩

private theorem prices_convex : Convex ℝ (prices V B) := by
  refine (convex_Ici _).inter (convex_halfSpace_le ?_ _)
  constructor
  · intro f g
    simp [sum_add_distrib]
  · intro c f
    simp [mul_sum]

private def point {α : Type*} (i : α) (b : ℝ) : α → ℝ := fun j ↦ if j = i then b else 0

private theorem separate (hB : 0 < B)
    (hn : ¬ ∃ p, Cover H p ∧ ∑ i, p i ≤ B) :
    ∃ (y : E → ℝ) (u : ℝ), (∀ e, 0 ≤ y e) ∧ 0 < u ∧ u < ∑ e, y e ∧
      ∀ i, B * load H y i < u := by
  have hd : Disjoint (totals H '' prices V B) (Set.Ici 1) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hp, hs⟩, rfl⟩ hh
    exact hn ⟨p, ⟨hp, hh⟩, hs⟩
  have hc : Continuous (totals H) :=
    continuous_pi fun e ↦ continuous_finsetSum (H e) fun i _ ↦ continuous_apply i
  obtain ⟨f, u, v, ha, huv, hb⟩ := geometric_hahn_banach_compact_closed
    (prices_convex.linear_image _) (prices_compact.image hc) (convex_Ici _) isClosed_Ici hd
  have hz : (0 : V → ℝ) ∈ prices V B := ⟨(Set.mem_Ici.mpr le_rfl), by simpa using hB.le⟩
  have hu : 0 < u := by simpa using ha _ ⟨0, hz, rfl⟩
  have h₁ := hb 1 (Set.mem_Ici.mpr le_rfl)
  let y := fun e : E ↦ f (point e 1)
  have expand (x : E → ℝ) : f x = ∑ e, x e * y e := by
    have he : (∑ e, x e • point e 1) = x := by
      ext e
      simp [point]
    exact (congrArg f he).symm.trans (by simp [map_sum, y])
  refine ⟨y, u, ?_, hu, ?_, ?_⟩
  · intro e
    by_contra! he
    have hp : 0 ≤ -f 1 / y e :=
      div_nonneg_of_nonpos (neg_nonpos.mpr (by linarith)) he.le
    have hin : 1 + (-f 1 / y e) • point e 1 ∈ Set.Ici (1 : E → ℝ) := by
      intro d
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact le_add_of_nonneg_right (mul_nonneg hp (by unfold point; split <;> norm_num))
    have h := hb _ hin
    rw [map_add, map_smul, smul_eq_mul, show f (point e 1) = y e from rfl,
      div_mul_cancel₀ _ he.ne] at h
    linarith
  · have h : u < f 1 := huv.trans h₁
    rw [expand] at h
    simpa using h
  · intro i
    have hi : point i B ∈ prices V B := by
      refine ⟨fun j ↦ ?_, by simp [point]⟩
      change 0 ≤ point i B j
      unfold point
      split <;> linarith
    have h := ha _ ⟨_, hi, rfl⟩
    rw [expand] at h
    simpa [totals, point, load, mul_sum, ite_mul, mul_ite] using h

private theorem cover_of_bound (hB : 0 < B)
    (h : ∀ w, Packing H w → ∑ e, w e ≤ B) :
    ∃ p, Cover H p ∧ ∑ i, p i ≤ B := by
  by_contra hn
  obtain ⟨y, u, hy, hu, hmass, hc⟩ := separate hB hn
  let w := fun e ↦ B * y e / u
  have hw : Packing H w := by
    refine ⟨fun e ↦ div_nonneg (mul_nonneg hB.le (hy e)) hu.le, ?_⟩
    intro i
    have eq : load H w i = B * load H y i / u := by
      simp [load, w, mul_sum, sum_div, mul_ite, ite_div]
    rw [eq, div_le_iff₀ hu, one_mul]
    exact (hc i).le
  have le := h w hw
  unfold w at le
  rw [← sum_div, ← mul_sum, div_le_iff₀ hu] at le
  exact (mul_lt_mul_of_pos_left hmass hB).not_ge le

/-- Finite fractional matching–cover duality for a hypergraph given by
a family of nonempty edges, allowing repetitions and arbitrary edge sizes. -/
theorem duality (H : E → Finset V) (he : ∀ e, (H e).Nonempty) :
    ∃ w p, Packing H w ∧ Cover H p ∧ ∑ e, w e = ∑ i, p i := by
  obtain ⟨w, hw, hm⟩ := greatest H he
  cases isEmpty_or_nonempty E with
  | inl h =>
    exact ⟨w, 0, hw, ⟨fun _ ↦ le_rfl, isEmptyElim⟩, by simp⟩
  | inr h =>
    obtain ⟨e⟩ := h
    have hp : Packing H (point e 1) := by
      refine ⟨fun i ↦ by unfold point; split <;> norm_num, ?_⟩
      intro i
      have le : load H (point e 1) i ≤ ∑ d, point e 1 d := by
        apply sum_le_sum
        intro d _
        split
        · exact le_rfl
        · unfold point; split <;> norm_num
      simpa [point] using le
    have pos : 0 < ∑ e, w e := lt_of_lt_of_le (by simp [point]) (hm _ hp)
    obtain ⟨p, hc, le⟩ := cover_of_bound pos hm
    exact ⟨w, p, hw, hc, le_antisymm (weak hw hc) le⟩

end ScheduleCollusion.Hypergraph
end
