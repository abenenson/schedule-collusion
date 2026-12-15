module

public import ScheduleCollusion.Konig
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Fractional matching and vertex cover duality

The bipartite double cover of a finite simple graph has an integral matching
and cover of equal size by König's theorem. Averaging the two copies of each
edge and each vertex gives half-integral witnesses in the original graph.
`weak` bounds every feasible real matching by every feasible real cover.
-/

@[expose] public section

namespace ScheduleCollusion.Fractional

open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The only values needed for optimal edge and vertex weights. -/
def Half (a : ℝ) : Prop := a = 0 ∨ a = 1 / 2 ∨ a = 1

/-- Symmetric edge weights with unit vertex capacities. -/
structure Matching (G : SimpleGraph V) (w : V → V → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ w i j
  symm : ∀ i j, w i j = w j i
  support : ∀ i j, ¬ G.Adj i j → w i j = 0
  capacity : ∀ i, ∑ j, w i j ≤ 1

/-- Nonnegative vertex weights covering every edge. -/
structure Cover (G : SimpleGraph V) (x : V → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ x i
  edge : ∀ i j, G.Adj i j → 1 ≤ x i + x j

/-- Total edge weight. The factor of two removes double counting. -/
def mass (w : V → V → ℝ) : ℝ := (∑ i, ∑ j, w i j) / 2

/-- Weak duality at an arbitrary coverage threshold, including nonpositive thresholds. -/
theorem Matching.bound {w : V → V → ℝ} (hw : Matching G w) {x : V → ℝ}
    (hx : ∀ i, 0 ≤ x i) {a : ℝ} (h : ∀ i j, G.Adj i j → a ≤ x i + x j) :
    mass w * a ≤ ∑ i, x i := by
  have total : (∑ i, ∑ j, w i j) * a ≤
      (∑ i, ∑ j, w i j * x i) + ∑ i, ∑ j, w i j * x j := by
    simp only [sum_mul, ← sum_add_distrib, ← mul_add]
    refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
    by_cases hij : G.Adj i j
    · exact mul_le_mul_of_nonneg_left (h i j hij) (hw.nonneg i j)
    · simp [hw.support i j hij]
  have row : (∑ i, ∑ j, w i j * x i) ≤ ∑ i, x i := by
    refine sum_le_sum fun i _ ↦ ?_
    rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right (hw.capacity i) (hx i)).trans_eq (one_mul _)
  have col : (∑ i, ∑ j, w i j * x j) ≤ ∑ i, x i := by
    rw [sum_comm]
    simp_rw [hw.symm]
    exact row
  unfold mass
  linarith

/-- No fractional matching outweighs a fractional vertex cover. -/
theorem weak {w : V → V → ℝ} {x : V → ℝ} (hw : Matching G w) (hx : Cover G x) :
    mass w ≤ ∑ i, x i := by
  simpa using hw.bound hx.nonneg hx.edge

private def bit (p : Prop) : ℝ := if p then 1 else 0

private theorem halves (p q : Prop) : Half ((bit p + bit q) / 2) := by
  by_cases hp : p <;> by_cases hq : q <;> norm_num [Half, bit, hp, hq]

private theorem bit_nonneg (p : Prop) : 0 ≤ bit p := by
  unfold bit
  split <;> norm_num

private theorem bits_cover {p q : Prop} (h : p ∨ q) : 1 ≤ bit p + bit q := by
  rcases h with hp | hq
  · simpa [bit, hp] using bit_nonneg q
  · simpa [bit, hq] using bit_nonneg p

private theorem bits_sum (S : Finset V) : ∑ i, bit (i ∈ S) = (S.card : ℝ) := by
  have aux (p : V → Prop) : ∑ i, bit (p i) = ((univ.filter p).card : ℝ) := by
    unfold bit
    rw [sum_boole]
  rw [aux (fun i ↦ i ∈ S)]
  simp

private theorem bits_le_one (p : V → Prop) (h : ∀ i j, p i → p j → i = j) :
    ∑ i, bit (p i) ≤ 1 := by
  unfold bit
  rw [sum_boole]
  have hc : (univ.filter p).card ≤ 1 :=
    card_le_one.mpr fun i hi j hj ↦ h i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
  exact_mod_cast hc

/-- Fractional matching and cover duality, attained on both sides by half-integral weights. -/
theorem duality (G : SimpleGraph V) :
    ∃ (w : V → V → ℝ) (x : V → ℝ), Matching G w ∧ Cover G x ∧
      (∀ i j, Half (w i j)) ∧ (∀ i, Half (x i)) ∧ mass w = ∑ i, x i := by
  obtain ⟨M, X, Y, hm, hc, eq⟩ := Bipartite.konig G.Adj
  let q := fun i j ↦ bit ((i, j) ∈ M)
  let w := fun i j ↦ (q i j + q j i) / 2
  let x := fun i ↦ (bit (i ∈ X) + bit (i ∈ Y)) / 2
  refine ⟨w, x, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, fun _ _ ↦ halves _ _, fun _ ↦ halves _ _, ?_⟩
  · exact fun _ _ ↦ div_nonneg (add_nonneg (bit_nonneg _) (bit_nonneg _)) (by norm_num)
  · intro i j
    exact congrArg (· / 2) (add_comm (q i j) (q j i))
  · intro i j hij
    have ha : (i, j) ∉ M := fun h ↦ hij (hm.allowed _ h)
    have hb : (j, i) ∉ M := fun h ↦ hij (hm.allowed _ h).symm
    simp [w, q, bit, ha, hb]
  · intro i
    have hr : (∑ j, q i j) ≤ 1 := bits_le_one (fun j ↦ (i, j) ∈ M)
      fun _ _ hp hq ↦ congrArg Prod.snd (hm.left hp hq rfl)
    have hl : (∑ j, q j i) ≤ 1 := bits_le_one (fun j ↦ (j, i) ∈ M)
      fun _ _ hp hq ↦ congrArg Prod.fst (hm.right hp hq rfl)
    simp only [w, ← sum_div, sum_add_distrib]
    linarith
  · exact fun _ ↦ div_nonneg (add_nonneg (bit_nonneg _) (bit_nonneg _)) (by norm_num)
  · intro i j hij
    unfold x
    linarith [bits_cover (hc i j hij), bits_cover (hc j i hij.symm)]
  · have hq : (∑ i, ∑ j, q i j) = (M.card : ℝ) := by
      simpa only [Fintype.sum_prod_type, q] using bits_sum M
    have ht : (∑ i, ∑ j, q j i) = (M.card : ℝ) := by rw [sum_comm, hq]
    simp only [mass, w, x, ← sum_div, sum_add_distrib, hq, ht, bits_sum, eq, Nat.cast_add]
    linarith

end
end ScheduleCollusion.Fractional
