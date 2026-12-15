module

public import ScheduleCollusion.Ledger.Allocation

/-!
# Sufficiency of the ledger

With at least k + 1 units available, no k players receive more than
all but one unit in a sourceless outcome. If there is an outside source,
uniform payment among sources also leaves at least one unit outside.
If all sources are inside, an eligible group was covered before the change.
-/

@[expose] public section

namespace ScheduleCollusion

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {B : ℝ}
  {T U : Outcome G} {S : Finset V}

/-- An outside source reserves at least a unit divided by the budget
if the number of inside sources is at most the budget minus one. -/
theorem withSources_outside (p : FreeLottery G)
    (h : ((S.filter (IsSource U)).card : ℝ) + 1 ≤ B) (ho : ∃ j ∉ S, IsSource U j) :
    ∑ i ∈ S, (withSources p).p U i ≤ 1 - 1 / B := by
  obtain ⟨j, hj, hs⟩ := ho
  have hu : ¬ Sourceless U := fun h ↦ h j hs
  let L := S.filter (IsSource U)
  have sub : L ⊂ sources U := by
    refine ⟨filter_subset_filter _ (subset_univ _), ?_⟩
    intro le
    exact hj (mem_filter.mp (le (mem_filter.mpr ⟨mem_univ _, hs⟩))).1
  have le : (L.card : ℝ) + 1 ≤ (sources U).card := by
    exact_mod_cast (show L.card + 1 ≤ (sources U).card from card_lt_card sub)
  have pos : 0 < (L.card : ℝ) + 1 := by positivity
  simp only [withSources, hu, ite_false, sourceShare, ← sum_div, sum_boole]
  rw [le_sub_iff_add_le]
  apply (add_le_add (div_le_div_of_nonneg_left (Nat.cast_nonneg L.card) pos le)
    (one_div_le_one_div_of_le pos h)).trans
  rw [← add_div, div_self pos.ne']

/-- A coalition containing all sources receives the whole prize when one exists. -/
theorem withSources_inside (p : FreeLottery G) (ht : ¬ Sourceless T)
    (ho : ∀ j ∉ S, ¬ IsSource T j) :
    ∑ i ∈ S, (withSources p).p T i = 1 := by
  rw [← (withSources p).sum_one T]
  apply sum_subset (subset_univ S)
  intro i _ hi
  simp [withSources, ht, sourceShare, ho i hi]

omit [Fintype V] in
/-- A source outside the changing coalition remains a source. -/
theorem Internal.persists (h : Internal T U S) {j : V} (hj : j ∉ S) (hs : IsSource T j) :
    IsSource U j := by
  intro i e
  exact hs i ((T.adj.mp (Outcome.scheduled e)).resolve_right fun f ↦ hj (h _ _ f e).1)

/-- The sufficient bound uses only the cap, the total budget and coverage. -/
theorem LedgerAllocation.gain (A : LedgerAllocation G k B) (h : (k : ℝ) + 1 ≤ B)
    (hB : 0 < B) : Gain (withSources (A.free hB)) k (1 - 1 / B) := by
  intro T U S hk hi
  let r := withSources (A.free hB)
  have nn : 0 ≤ ∑ i ∈ S, r.p T i := sum_nonneg fun i _ ↦ r.nonneg T i
  have step : 1 / B ≤ 1 := by
    rw [div_le_iff₀ hB]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  by_cases hu : Sourceless U
  · have le : ∑ i ∈ S, r.p U i ≤ ∑ _i ∈ S, 1 / B := sum_le_sum fun i _ ↦ A.cap hB hu i
    apply le.trans
    rw [sum_const, nsmul_eq_mul, mul_one_div]
    apply le_trans _ (le_add_of_nonneg_left nn)
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hB]
    linarith [show (S.card : ℝ) ≤ k by exact_mod_cast hk]
  by_cases ho : ∃ j ∉ S, IsSource U j
  · have le : ((S.filter (IsSource U)).card : ℝ) ≤ k := by
      exact_mod_cast (card_filter_le S _).trans hk
    exact (withSources_outside _ ((add_le_add_left le 1).trans h) ho).trans
      (le_add_of_nonneg_left nn)
  push Not at ho
  have le : ∑ i ∈ S, r.p U i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ r.nonneg U i)).trans_eq
      (r.sum_one U)
  have old : 1 / B ≤ ∑ i ∈ S, r.p T i := by
    by_cases ht : Sourceless T
    · unfold Sourceless at hu
      push Not at hu
      obtain ⟨i, hs⟩ := hu
      have inside : i ∈ S := by_contra fun e ↦ ho i e hs
      apply A.demand hB ht hk (i := i)
      apply insert_subset inside
      intro j hj
      have e := mem_beaters.mp hj
      have f := (U.adj.mp (Outcome.scheduled e)).resolve_left (hs j)
      exact (hi _ _ e f).1
    have all : ∀ j ∉ S, ¬ IsSource T j := fun j hj hs ↦ ho j hj (hi.persists hj hs)
    exact step.trans_eq (withSources_inside _ ht all).symm
  change ∑ i ∈ S, r.p U i ≤ (∑ i ∈ S, r.p T i) + (1 - 1 / B)
  linarith

/-- For any coalition size k, a ledger of mass at least k + 1 is sharp for
unrestricted rules. For pairs this starts at three, for triples at four. -/
theorem alpha_ledger (h : (k : ℝ) + 1 ≤ Kk G k) :
    IsLeast (bounds G k) (1 - 1 / Kk G k) := by
  have hp : 0 < Kk G k := lt_of_lt_of_le (by positivity) h
  let A := ledgerAllocation G k
  refine ⟨⟨withSources (A.free hp), withSources_consistent _, A.gain h hp⟩, ?_⟩
  rintro a ⟨r, hc, hg⟩
  have le : 1 - a ≤ 1 / Kk G k := by
    rw [le_div_iff₀ hp, mul_comm]
    exact ledger_bound hc hg
  linarith

end ScheduleCollusion
