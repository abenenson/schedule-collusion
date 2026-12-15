module

public import ScheduleCollusion.Triple.Short
public import ScheduleCollusion.TheoremA

/-!
# Requiring an unbeaten winner whenever possible

The stronger axiom retains the cyclic optimum. When trees are present,
the rule can mix their local source lotteries.
-/

@[expose] public section

noncomputable section
namespace ScheduleCollusion

open SimpleGraph Finset Triple
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- At ties, defeated players are now excluded from the lottery. -/
def SourceSupported (r : Rule G) : Prop :=
  SourceConsistent r ∧ ∀ T, ¬ Sourceless T → ∀ i, ¬ IsSource T i → r.p T i = 0

/-- Pair bounds with the additional source-support requirement. -/
def supportedBounds (G : SimpleGraph V) : Set ℝ :=
  {a | ∃ r : Rule G, SourceSupported r ∧ Gain r 2 a}

/-- Pair bounds with source support and monotonicity. -/
def supportedMonotoneBounds (G : SimpleGraph V) : Set ℝ :=
  {a | ∃ r : Rule G, SourceSupported r ∧ MonotoneRule r ∧ Gain r 2 a}

/-- The set of all tree components, including singletons. -/
def trees (G : SimpleGraph V) : Finset G.ConnectedComponent :=
  (Set.toFinite {c : G.ConnectedComponent | c.toSimpleGraph.IsTree}).toFinset

theorem mem_trees {c : G.ConnectedComponent} : c ∈ trees G ↔ c.toSimpleGraph.IsTree := by
  simp [trees]

/-- With no trees the original price survives. A singleton or an edge gives
zero. Otherwise each tree contributes two sources to the extremal outcome. -/
def supportedPrice (G : SimpleGraph V) : ℝ :=
  if NoTreeComponent G then 1 - 1 / K G
  else if ∃ c ∈ trees G, c.supp.ncard ≤ 2 then 0
  else 1 / (2 * (trees G).card : ℝ)

namespace Supported

theorem cyclic [Nonempty V] (h : NoTreeComponent G) :
    1 - 1 / K G ∈ supportedMonotoneBounds G := by
  by_cases he : G = ⊤
  · subst G
    obtain ⟨r, hc, hm, hg⟩ := (alpha_cyclic_monotone h).1
    refine ⟨r, ⟨hc, ?_⟩, hm, hg⟩
    intro T ht i hi
    unfold Sourceless at ht
    push Not at ht
    obtain ⟨j, hj⟩ := ht
    have hu : UniqueSource T j := by
      refine ⟨hj, fun k hk ↦ ?_⟩
      by_contra hn
      exact (T.adj.mp hn).elim (hj k) (hk j)
    exact hc.zero hu fun eq ↦ hi (eq.symm ▸ hj)
  obtain ⟨p, hm, hg⟩ := uniform_upper h (two_le_K h he)
  refine ⟨_, ⟨withSources_consistent p, ?_⟩, hm, hg⟩
  intro T ht i hi
  simp [withSources, ht, sourceShare, hi]

private theorem half {c : G.ConnectedComponent} {r : Rule G}
    (eq : ∀ T i, r.p T i = (if i ∈ unbeaten c T then 1 else 0) / (unbeaten c T).card)
    {T U : Outcome G} {i j : V} (hf : Flip T U i j) :
    r.p U i + r.p U j ≤ r.p T i + r.p T j +
      if G.connectedComponentMk i = c then 1 / 2 else 0 := by
  have hi : i ∉ unbeaten c U := fun h ↦ (member.mp h).2 j hf.2.1
  have hz : r.p U i = 0 := by simp [eq, hi]
  by_cases hj : j ∈ unbeaten c U
  · have hc := c.mem_supp_of_adj_mem_supp (member.mp hj).1 (Outcome.scheduled hf.2.1)
    rw [ite_eq_left (show G.connectedComponentMk i = c from hc)]
    by_cases hn : 2 ≤ (unbeaten c U).card
    · have bound : r.p U j ≤ 1 / 2 := by
        rw [eq, ite_eq_left hj]
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
      linarith [r.nonneg T i, r.nonneg T j]
    have only (x : V) (hx : x ≠ i) (hy : x ≠ j) : r.p T x = 0 := by
      have out : x ∉ unbeaten c T := by
        intro hm
        have mem : x ∈ unbeaten c U := member.mpr ⟨(member.mp hm).1, hf.symm.source (member.mp hm).2 hx⟩
        exact hy (card_le_one.mp (show (unbeaten c U).card ≤ 1 by omega) _ mem _ hj)
      simp [eq, out]
    have ne := (Outcome.scheduled hf.1).ne
    have one : r.p T i + r.p T j = 1 := by
      rw [← sum_pair ne, ← r.sum_one T]
      apply sum_subset (subset_univ _)
      intro x _ hx
      simp only [mem_insert, mem_singleton, not_or] at hx
      exact only x hx.1 hx.2
    linarith [r.pair_le_one U ne]
  have hz' : r.p U j = 0 := by simp [eq, hj]
  split <;> linarith [r.nonneg T i, r.nonneg T j]

theorem small {c : G.ConnectedComponent} (ht : c.toSimpleGraph.IsTree) (hn : c.supp.ncard ≤ 2) :
    0 ∈ supportedMonotoneBounds G := by
  have cap (T : Outcome G) : (unbeaten c T).card ≤ 1 := by
    have := count_lt ht T
    omega
  obtain ⟨r, hc, hm, eq, hg⟩ := local_split ht 2 1 le_rfl cap
  refine ⟨r, ⟨hc, ?_⟩, hm, by simpa using hg⟩
  intro T _ i hi
  have out : i ∉ unbeaten c T := fun h ↦ hi (member.mp h).2
  simp [eq, out]

theorem mix (hn : (trees G).Nonempty) :
    1 / (2 * (trees G).card : ℝ) ∈ supportedMonotoneBounds G := by
  have pos : (0 : ℝ) < (trees G).card := by exact_mod_cast card_pos.mpr hn
  have loc (c : ↥(trees G)) := local_split (mem_trees.mp c.property) 2
    (Fintype.card V + 1) (by omega) (fun T ↦ (card_le_univ _).trans (by omega))
  choose q hc hm eq _ using loc
  let r : Rule G := {
    p := fun T i ↦ (∑ c, (q c).p T i) / (trees G).card
    nonneg := fun T i ↦ div_nonneg (sum_nonneg fun c _ ↦ (q c).nonneg _ _) pos.le
    sum_one := fun T ↦ by
      rw [← sum_div, sum_comm]
      simp [Rule.sum_one, div_self pos.ne'] }
  refine ⟨r, ⟨?_, ?_⟩, ?_, (pairGain_iff r _).mp ⟨by positivity, ?_⟩⟩
  · intro T i hi
    have hs (c : ↥(trees G)) := hc c T i hi
    simp [r, hs, div_self pos.ne']
  · intro T _ i hi
    have out (c : ↥(trees G)) : i ∉ unbeaten c.val T := fun h ↦ hi (member.mp h).2
    simp [r, eq, out]
  · intro T U i j hf
    exact div_le_div_of_nonneg_right (sum_le_sum fun c _ ↦ hm c T U i j hf) pos.le
  intro T U i j hf
  have le := sum_le_sum (s := univ) (fun c _ ↦ half (eq c) hf)
  have cap : (∑ c : ↥(trees G), if G.connectedComponentMk i = c.val then
      (1 : ℝ) / 2 else 0) ≤ 1 / 2 := by
    by_cases h : G.connectedComponentMk i ∈ trees G
    · let a : ↥(trees G) := ⟨_, h⟩
      rw [sum_eq_single a]
      · simp [a]
      · intro b _ ne
        exact ite_eq_right fun e ↦ ne (Subtype.ext e.symm)
      simp
    have no (c : ↥(trees G)) : G.connectedComponentMk i ≠ c.val :=
      fun e ↦ h (e.symm ▸ c.property)
    simp [no]
  simp only [sum_add_distrib] at le
  rw [← div_div]
  simp only [r, ← add_div]
  exact div_le_div_of_nonneg_right (le.trans (add_le_add le_rfl cap)) pos.le

end Supported
end ScheduleCollusion
end
