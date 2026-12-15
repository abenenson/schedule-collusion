module

public import ScheduleCollusion.Bipartite
public import ScheduleCollusion.Ledger.Optimum
public import ScheduleCollusion.Ledger.Two

/-!
# Coalitions on bipartite schedules

A single vertex cover pays for every eligible group in every sourceless
outcome. Its lottery stays fixed until a source appears.
-/

@[expose] public section

namespace ScheduleCollusion

open SimpleGraph
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {D : Finset V}

/-- On bipartite schedules without tree components, larger coalitions
leave the packing number unchanged from its value at two. -/
theorem Kk_bipartite (h : NoTreeComponent G) (hb : G.IsBipartite) (hk : 2 ≤ k) :
    Kk G k = matchingNumber G := by
  obtain ⟨eq, D, hd, cover⟩ := bipartite_optima h hb
  apply le_antisymm
  · rcases (ledger_attained G k).1 with zero | ⟨T, w, ht, hw, mass⟩
    · rw [zero]
      positivity
    let p := fun i ↦ if i ∈ D then (1 : ℝ) else 0
    have nn (i : V) : 0 ≤ p i := by unfold p; split <;> norm_num
    have hc : Hypergraph.Cover (ledger T k) p := by
      refine ⟨nn, ?_⟩
      rintro ⟨i, _⟩
      have loss : ∃ j, T.beats j i := by
        by_contra! hn
        exact ht i hn
      obtain ⟨j, e⟩ := loss
      change 1 ≤ ∑ a ∈ closedBeaters T i, p a
      obtain ⟨a, ha, hD⟩ : ∃ a ∈ closedBeaters T i, a ∈ D := by
        rcases cover _ _ (Outcome.scheduled e) with hj | hi
        · exact ⟨j, mem_insert_of_mem (mem_beaters.mpr e), hj⟩
        exact ⟨i, mem_insert_self _ _, hi⟩
      exact (show 1 = p a from (ite_eq_left hD).symm).trans_le
        (single_le_sum (fun a _ ↦ nn a) ha)
    rw [← mass, ← hd]
    simpa [p] using Hypergraph.weak hw hc
  rw [← eq, ← Kk_two]
  rcases (ledger_attained G 2).1 with zero | ⟨T, w, ht, hw, mass⟩
  · exact zero.trans_le ((ledger_attained G k).2 (.inl rfl))
  obtain ⟨p, hp, le⟩ := ledger_cover ht k
  have hc : Hypergraph.Cover (ledger T 2) p :=
    ⟨hp.nonneg, fun e ↦ hp.edge ⟨e.val, e.property.trans hk⟩⟩
  rw [← mass]
  exact (Hypergraph.weak hw hc).trans le

private noncomputable def fixed (G : SimpleGraph V) (D : Finset V) (hd : 0 < (D.card : ℝ)) :
    FreeLottery G where
  p _ i := (if i ∈ D then 1 else 0) / (D.card : ℝ)
  nonneg _ _ _ := by split <;> positivity
  sum_one _ _ := by
    rw [← sum_div]
    simpa using div_self hd.ne'

private theorem fixed_gain (hk : 2 ≤ k) (hr : k ≤ D.card) (hd : 0 < (D.card : ℝ))
    (cover : ∀ i j, G.Adj i j → i ∈ D ∨ j ∈ D) :
    Gain (withSources (fixed G D hd)) k (1 - 1 / (D.card : ℝ)) := by
  let p := fixed G D hd
  let r := withSources p
  intro T U S hs hi
  have step : 1 / (D.card : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hd, one_mul]
    exact_mod_cast (show 1 ≤ D.card by omega)
  have free : ∑ i ∈ S, r.p T i ≤ (∑ i ∈ S, r.p T i) + (1 - 1 / (D.card : ℝ)) :=
    le_add_of_nonneg_right (sub_nonneg.mpr step)
  by_cases same : T = U
  · exact same ▸ free
  obtain ⟨i, j, e, f⟩ := exists_reversal same
  obtain ⟨h₁, h₂⟩ := hi i j e f
  have le : ∑ a ∈ S, r.p U a ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ ↦ r.nonneg U a)).trans_eq
      (r.sum_one U)
  by_cases outside : ∃ a ∉ S, IsSource U a
  · have lt : S.filter (IsSource U) ⊂ S := by
      refine ⟨filter_subset _ _, fun sub ↦ ?_⟩
      exact (mem_filter.mp (sub h₁)).2 j f
    have bound : ((S.filter (IsSource U)).card : ℝ) + 1 ≤ D.card := by
      exact_mod_cast Nat.succ_le_of_lt ((card_lt_card lt).trans_le (hs.trans hr))
    exact (withSources_outside p bound outside).trans
      (le_add_of_nonneg_left (sum_nonneg fun a _ ↦ r.nonneg T a))
  push Not at outside
  by_cases ht : Sourceless T
  · by_cases hu : Sourceless U
    · simpa only [r, p, withSources_free, hu, ht, fixed] using free
    obtain ⟨a, ha, hD⟩ : ∃ a ∈ S, a ∈ D :=
      (cover _ _ (Outcome.scheduled e)).elim
        (fun h ↦ ⟨i, h₁, h⟩) (fun h ↦ ⟨j, h₂, h⟩)
    have old : 1 / (D.card : ℝ) ≤ ∑ a ∈ S, r.p T a := by
      apply le_trans _ (single_le_sum (fun a _ ↦ r.nonneg T a) ha)
      simp [r, p, withSources_free, ht, fixed, hD]
    exact le.trans (by linarith)
  have all : ∀ a ∉ S, ¬ IsSource T a :=
    fun a ha src ↦ outside a ha (hi.persists ha src)
  rw [withSources_inside _ ht all]
  exact le.trans (le_add_of_nonneg_right (sub_nonneg.mpr step))

/-- A fixed minimum vertex cover attains the ledger bound, even monotonically,
for every coalition size between two and the matching number inclusive. -/
theorem alpha_bipartite (h : NoTreeComponent G) (hb : G.IsBipartite) (hk : 2 ≤ k)
    (hr : k ≤ matchingNumber G) :
    IsLeast (bounds G k) (1 - 1 / (matchingNumber G : ℝ)) ∧
    IsLeast (monotoneBounds G k) (1 - 1 / (matchingNumber G : ℝ)) := by
  obtain ⟨_, D, eq, cover⟩ := bipartite_optima h hb
  rw [← eq] at hr ⊢
  have hd : 0 < (D.card : ℝ) := by exact_mod_cast (show 0 < D.card by omega)
  let p := fixed G D hd
  have hc := withSources_consistent p
  have hm := withSources_monotone p (fun _ _ _ _ _ _ _ ↦ le_rfl)
  have hg := fixed_gain hk hr hd cover
  have lower (a : ℝ) (r : Rule G) (c : SourceConsistent r) (g : Gain r k a) :
      1 - 1 / (D.card : ℝ) ≤ a := by
    have b := ledger_bound c g
    rw [Kk_bipartite h hb hk, ← eq] at b
    rw [sub_le_comm, le_div_iff₀ hd, mul_comm]
    exact b
  exact ⟨⟨⟨_, hc, hg⟩, fun _ ⟨r, c, g⟩ ↦ lower _ r c g⟩,
    ⟨⟨_, hc, hm, hg⟩, fun _ ⟨r, c, _, g⟩ ↦ lower _ r c g⟩⟩

end ScheduleCollusion
