module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Order.Compact

/-!
# Finite hypergraph packing and covering

Edges may repeat. Nonnegative packing weights consume one unit of capacity
at each incident vertex per unit of weight. Vertex prices cover an edge if
their sum there reaches one.
-/

@[expose] public section

noncomputable section
namespace ScheduleCollusion.Hypergraph

open Finset
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] {H : E → Finset V}

/-- Total packing weight incident to a vertex. -/
def load (H : E → Finset V) (w : E → ℝ) (i : V) : ℝ :=
  ∑ e, if i ∈ H e then w e else 0

/-- A fractional edge packing with unit vertex capacities. -/
structure Packing (H : E → Finset V) (w : E → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ w e
  capacity : ∀ i, load H w i ≤ 1

/-- A nonnegative vertex cover with unit demand on each edge. -/
structure Cover (H : E → Finset V) (p : V → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  edge : ∀ e, 1 ≤ ∑ i ∈ H e, p i

variable {w : E → ℝ} {p : V → ℝ}

omit [Fintype V] in
theorem Packing.le_one (hw : Packing H w) (he : ∀ e, (H e).Nonempty) (e : E) :
    w e ≤ 1 := by
  obtain ⟨i, hi⟩ := he e
  refine le_trans ?_ (hw.capacity i)
  have h := single_le_sum (s := univ) (f := fun f ↦ if i ∈ H f then w f else 0)
    (fun f _ ↦ by split; exact hw.nonneg _; exact le_rfl) (mem_univ e)
  simpa only [load, hi, ite_true] using h

/-- Weighted summation also works at a possibly negative common demand. -/
theorem Packing.bound (hw : Packing H w) (hp : ∀ i, 0 ≤ p i) {d : ℝ}
    (hd : ∀ e, d ≤ ∑ i ∈ H e, p i) : (∑ e, w e) * d ≤ ∑ i, p i := by
  rw [sum_mul]
  calc
    _ ≤ ∑ e, w e * ∑ i ∈ H e, p i :=
      sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (hd e) (hw.nonneg e)
    _ = ∑ i, load H w i * p i := by
      simp only [load, sum_mul]
      rw [sum_comm (s := (univ : Finset V))]
      apply sum_congr rfl
      intro e _
      simp [ite_mul, mul_sum]
    _ ≤ _ := sum_le_sum fun i _ ↦ mul_le_of_le_one_left (hp i) (hw.capacity i)

theorem weak (hw : Packing H w) (hp : Cover H p) : ∑ e, w e ≤ ∑ i, p i := by
  simpa using hw.bound hp.nonneg hp.edge

omit [Fintype V] in
theorem greatest (H : E → Finset V) (he : ∀ e, (H e).Nonempty) :
    ∃ w, Packing H w ∧ ∀ q, Packing H q → ∑ e, q e ≤ ∑ e, w e := by
  have hcont : Continuous (load H) := by
    apply continuous_pi
    intro i
    apply continuous_finsetSum
    intro e _
    by_cases h : i ∈ H e
    · simp only [h, ite_true]
      exact continuous_apply e
    · simp only [h, ite_false]
      exact continuous_const
  have hc : IsClosed {q | Packing H q} := by
    have eq : {q | Packing H q} = Set.Ici (0 : E → ℝ) ∩ {q | load H q ≤ 1} := by
      ext q
      exact ⟨fun h ↦ ⟨h.nonneg, h.capacity⟩, fun h ↦ ⟨h.1, h.2⟩⟩
    rw [eq]
    exact isClosed_Ici.inter (isClosed_le hcont continuous_const)
  have hcomp : IsCompact {q | Packing H q} := by
    apply (isCompact_Icc (a := (0 : E → ℝ)) (b := 1)).of_isClosed_subset hc
    exact fun q h ↦ ⟨h.nonneg, h.le_one he⟩
  have hn : Packing H 0 := ⟨fun _ ↦ le_rfl, fun i ↦ by simp [load]⟩
  have hsum : Continuous (fun q : E → ℝ ↦ ∑ e, q e) :=
    continuous_finsetSum _ fun e _ ↦ continuous_apply e
  obtain ⟨w, hw, hmax⟩ := hcomp.exists_isMaxOn ⟨0, hn⟩ hsum.continuousOn
  exact ⟨w, hw, fun _ h ↦ hmax h⟩

end ScheduleCollusion.Hypergraph
end
