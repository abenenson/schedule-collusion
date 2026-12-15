module

public import ScheduleCollusion.Ledger.Model
public import ScheduleCollusion.Fill
public import ScheduleCollusion.Sources

/-!
# From the ledger to a lottery

Cap a minimum cover at one and raise it to the common budget. This can
be done independently at every sourceless outcome. No compatibility of
the chosen covers is required for the unrestricted gain bound.
-/

@[expose] public section

noncomputable section
namespace ScheduleCollusion

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {B : ℝ}

/-- Capped payments of B units covering every eligible group on the
sourceless domain. Values elsewhere are unused. -/
structure LedgerAllocation (G : SimpleGraph V) (k : ℕ) (B : ℝ) where
  pay : Outcome G → V → ℝ
  units : ∀ T, Sourceless T → Units univ (pay T)
  total : ∀ T, Sourceless T → ∑ i, pay T i = B
  covers : ∀ T, Sourceless T → Hypergraph.Cover (ledger T k) (pay T)

/-- Cap and fill a cover for one outcome. -/
theorem allocation_at (T : Outcome G) (k : ℕ) :
    ∃ q : V → ℝ, Sourceless T → Units univ q ∧ ∑ i, q i = Kk G k ∧
      Hypergraph.Cover (ledger T k) q := by
  by_cases ht : Sourceless T
  · obtain ⟨p, hp, hs⟩ := ledger_cover ht k
    let x := fun i ↦ min (p i) 1
    have hx : Units univ x := ⟨fun i ↦ le_min (hp.nonneg i) zero_le_one,
      fun i ↦ min_le_right _ _, fun i h ↦ (h (mem_univ i)).elim⟩
    have le : ∑ i, x i ≤ Kk G k := (sum_le_sum fun _ _ ↦ min_le_left _ _).trans hs
    obtain ⟨q, hq, hle, eq⟩ := hx.fill le (by simpa using Kk_le_card G k)
    refine ⟨q, fun _ ↦ ⟨hq, eq, hq.nonneg, ?_⟩⟩
    intro e
    by_cases he : ∀ i ∈ ledger T k e, p i ≤ 1
    · exact (hp.edge e).trans (sum_le_sum fun i hi ↦
        (min_eq_left (he i hi)).symm.trans_le (hle i))
    push Not at he
    obtain ⟨i, hi, hgt⟩ := he
    exact ((min_eq_right hgt.le).symm.trans_le (hle i)).trans
      (single_le_sum (fun j _ ↦ hq.nonneg j) hi)
  exact ⟨0, fun h ↦ (ht h).elim⟩

/-- A common allocation exists at the ledger maximum. -/
def ledgerAllocation (G : SimpleGraph V) (k : ℕ) : LedgerAllocation G k (Kk G k) where
  pay T := (allocation_at T k).choose
  units T h := ((allocation_at T k).choose_spec h).1
  total T h := ((allocation_at T k).choose_spec h).2.1
  covers T h := ((allocation_at T k).choose_spec h).2.2

namespace LedgerAllocation

variable (A : LedgerAllocation G k B)

/-- Normalize to a lottery on the sourceless domain. -/
def free (hB : 0 < B) : FreeLottery G where
  p T i := A.pay T i / B
  nonneg := by
    exact fun T ht i ↦ div_nonneg ((A.units T ht).nonneg i) hB.le
  sum_one := by
    intro T ht
    rw [← sum_div, A.total T ht, div_self hB.ne']

theorem cap (hB : 0 < B) {T : Outcome G} (ht : Sourceless T) (i : V) :
    (withSources (A.free hB)).p T i ≤ 1 / B := by
  rw [withSources_free _ ht]
  exact div_le_div_of_nonneg_right ((A.units T ht).cap i) hB.le

theorem demand (hB : 0 < B) {T : Outcome G} (ht : Sourceless T)
    {S : Finset V} (hk : S.card ≤ k) {i : V} (hi : closedBeaters T i ⊆ S) :
    1 / B ≤ ∑ j ∈ S, (withSources (A.free hB)).p T j := by
  let e : Eligible T k := ⟨i, (card_le_card hi).trans hk⟩
  have le : 1 ≤ ∑ j ∈ S, A.pay T j := ((A.covers T ht).edge e).trans
    (sum_le_sum_of_subset_of_nonneg hi (fun j _ _ ↦ (A.units T ht).nonneg j))
  simp only [withSources_free _ ht, free, ← sum_div]
  exact div_le_div_of_nonneg_right le hB.le

end LedgerAllocation
end ScheduleCollusion
end
