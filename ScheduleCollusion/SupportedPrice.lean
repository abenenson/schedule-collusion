module

public import ScheduleCollusion.Supported

/-!
# The sharp price of requiring support on unbeaten players

Force two possible winners in each large tree, both beating the same
opponent. After either throws to that opponent both endpoints have lost.
-/

public section

namespace ScheduleCollusion

open SimpleGraph Finset Triple
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

namespace Supported

omit [Fintype V] in
private theorem one_tree (ht : G.IsTree) (hn : 3 ≤ Nat.card V) : SoleTree G := by
  obtain ⟨x⟩ := ht.connected.nonempty
  let c := G.connectedComponentMk x
  have all : c.supp = Set.univ := Set.eq_univ_of_forall fun i ↦
    ConnectedComponent.sound (ht.connected i x)
  refine ⟨c, ⟨c.connected_toSimpleGraph, ht.isAcyclic.induce c.supp⟩, ?_, ?_⟩
  · rw [all, Set.ncard_univ]
    exact hn
  intro d _
  obtain ⟨i, hi⟩ := d.nonempty_supp
  exact ConnectedComponent.eq_of_common_vertex hi (by rw [all]; trivial)

private def Pattern (T : Outcome G) (a b d : V) :=
  T.beats a b ∧ T.beats d b ∧ a ≠ d ∧ ∀ i, IsSource T i → i = a ∨ i = d

private theorem profile (hc : G.Connected) (hn : G.IsTree → 3 ≤ Nat.card V) :
    ∃ T : Outcome G, (¬ G.IsTree → Sourceless T) ∧
      (G.IsTree → ∃ a b d, Pattern T a b d) := by
  by_cases ht : G.IsTree
  · obtain ⟨T, a, b, d, _, ne, _, _, ⟨U, hu, fu⟩, ⟨W, hw, fw⟩⟩ :=
      obstruction (one_tree ht (hn ht))
    refine ⟨T, fun h ↦ (h ht).elim, fun _ ↦ ⟨a, b, d, fw.1, fu.1, ne, ?_⟩⟩
    intro i hi
    exact or_iff_not_imp_right.mpr fun he ↦ hu.2 i (fu.symm.source hi he)
  obtain ⟨T, hs⟩ := connected_sourceless hc ht
  exact ⟨T, fun _ ↦ hs, fun h ↦ (ht h).elim⟩

private theorem joint (hn : ∀ c ∈ trees G, 3 ≤ c.supp.ncard) :
    ∃ (T : Outcome G) (a b d : ↥(trees G) → V),
      (∀ c, T.beats (a c) (b c) ∧ T.beats (d c) (b c) ∧ a c ≠ d c) ∧
      ∀ i, IsSource T i → ∃ c, i = a c ∨ i = d c := by
  have loc (c : G.ConnectedComponent) :=
    profile c.connected_toSimpleGraph (fun h ↦ hn c (mem_trees.mpr h))
  choose F hs hp using loc
  let R := fun i j ↦ ∃ (c : G.ConnectedComponent) (hi : i ∈ c.supp) (hj : j ∈ c.supp),
    (F c).beats ⟨i, hi⟩ ⟨j, hj⟩
  have ha : ∀ i j, R i j → ¬ R j i := by
    rintro i j ⟨c, hi, hj, e⟩ ⟨d, hj', hi', e'⟩
    obtain rfl := ConnectedComponent.eq_of_common_vertex hi hi'
    exact (F c).asymm e e'
  have he : ∀ i j, R i j → G.Adj i j := by
    rintro i j ⟨c, hi, hj, e⟩
    exact (F c).adj.mpr (.inl e)
  obtain ⟨T, lift⟩ := extend_orientation R ha he
  have pat (c : ↥(trees G)) := hp c.val (mem_trees.mp c.property)
  choose a b d h using pat
  refine ⟨T, fun c ↦ (a c).val, fun c ↦ (b c).val, fun c ↦ (d c).val, ?_, ?_⟩
  · intro c
    exact ⟨lift _ _ ⟨_, (a c).property, (b c).property, (h c).1⟩,
      lift _ _ ⟨_, (d c).property, (b c).property, (h c).2.1⟩,
      fun eq ↦ (h c).2.2.1 (Subtype.ext eq)⟩
  intro i hi
  let c := G.connectedComponentMk i
  have mem : i ∈ c.supp := rfl
  have src : IsSource (F c) ⟨i, mem⟩ :=
    fun j e ↦ hi j.val (lift _ _ ⟨c, j.property, mem, e⟩)
  have ht : c.toSimpleGraph.IsTree := by
    by_contra no
    exact hs c no _ src
  let t : ↥(trees G) := ⟨c, mem_trees.mpr ht⟩
  exact ⟨t, ((h t).2.2.2 ⟨i, mem⟩ src).imp (congrArg Subtype.val) (congrArg Subtype.val)⟩

private theorem limit {T : Outcome G} {r : Rule G} {g : ℝ}
    (ht : (trees G).Nonempty) (hc : SourceSupported r) (hg : PairGain r g)
    {a b d : V} (ha : T.beats a b) (hd : T.beats d b) (ne : a ≠ d) : r.p T a ≤ g := by
  obtain ⟨U, hf⟩ := exists_flip ha
  obtain ⟨c, hm⟩ := ht
  obtain ⟨i, hi⟩ := zero_exists (mem_trees.mp hm) U
  have hu : ¬ Sourceless U := fun h ↦ h i (source_of_zero hi)
  have za := hc.2 U hu a fun h ↦ h b hf.2.1
  have zb := hc.2 U hu b fun h ↦ h d (hf.keep hd (.inl ne.symm))
  linarith [hg.2 _ _ _ _ hf.symm, r.nonneg T b]

theorem lower {r : Rule G} {g : ℝ} (ht : (trees G).Nonempty)
    (hn : ∀ c ∈ trees G, 3 ≤ c.supp.ncard) (hc : SourceSupported r) (hg : Gain r 2 g) :
    1 / (2 * (trees G).card : ℝ) ≤ g := by
  obtain ⟨T, a, b, d, hit, cover⟩ := joint hn
  have bound := (pairGain_iff r g).mpr hg
  have sourced : ¬ Sourceless T := by
    obtain ⟨c, hm⟩ := ht
    obtain ⟨i, hi⟩ := zero_exists (mem_trees.mp hm) T
    exact fun h ↦ h i (source_of_zero hi)
  let S := fun c ↦ ({a c, d c} : Finset V)
  have total : ∑ i ∈ univ.biUnion S, r.p T i = 1 := by
    rw [← r.sum_one T]
    refine sum_subset (subset_univ _) fun i _ hi ↦ hc.2 T sourced i fun h ↦ ?_
    obtain ⟨c, e⟩ := cover _ h
    exact hi (mem_biUnion.mpr ⟨c, mem_univ _, by simpa [S] using e⟩)
  have each (i : V) (hi : i ∈ univ.biUnion S) : r.p T i ≤ g := by
    obtain ⟨c, _, hm⟩ := mem_biUnion.mp hi
    obtain ⟨ha, hd, ne⟩ := hit c
    simp only [S, mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact limit ht hc bound ha hd ne
    exact limit ht hc bound hd ha ne.symm
  have le := sum_le_sum each
  rw [total, sum_const, nsmul_eq_mul] at le
  have boundSize : (univ.biUnion S).card ≤ (trees G).card * 2 := by
    apply (card_biUnion_le).trans
    simpa using sum_le_sum (s := univ) (fun c _ ↦ (show (S c).card ≤ 2 from card_le_two))
  have sz : ((univ.biUnion S).card : ℝ) ≤ (trees G).card * (2 : ℝ) := by
    exact_mod_cast boundSize
  have val := le.trans (mul_le_mul_of_nonneg_right sz hg.nonneg)
  have pos : (0 : ℝ) < (trees G).card := by exact_mod_cast card_pos.mpr ht
  rw [div_le_iff₀ (by positivity)]
  linarith

end Supported

/-- Complete pair classification when all prize mass must go to sources
whenever any exist. Monotonicity is free under this stronger axiom. -/
theorem alpha_supported [Nonempty V] (G : SimpleGraph V) :
    IsLeast (supportedBounds G) (supportedPrice G) ∧
    IsLeast (supportedMonotoneBounds G) (supportedPrice G) := by
  suffices h : supportedPrice G ∈ supportedMonotoneBounds G ∧
      ∀ g ∈ supportedBounds G, supportedPrice G ≤ g by
    obtain ⟨⟨r, hc, hm, hg⟩, hl⟩ := h
    exact ⟨⟨⟨r, hc, hg⟩, fun _ ↦ hl _⟩,
      ⟨r, hc, hm, hg⟩, fun _ ⟨q, hq, _, h⟩ ↦ hl _ ⟨q, hq, h⟩⟩
  unfold supportedPrice
  split
  · rename_i h
    refine ⟨Supported.cyclic h, ?_⟩
    rintro _ ⟨q, hq, ha⟩
    exact (alpha_cyclic h).2 ⟨q, hq.1, ha⟩
  rename_i no
  unfold NoTreeComponent at no
  push Not at no
  have ht : (trees G).Nonempty := ⟨_, mem_trees.mpr no.choose_spec⟩
  split
  · rename_i h
    obtain ⟨c, hc, hn⟩ := h
    refine ⟨Supported.small (mem_trees.mp hc) hn, ?_⟩
    rintro _ ⟨_, _, hg⟩
    exact hg.nonneg
  rename_i h
  push Not at h
  refine ⟨Supported.mix ht, ?_⟩
  rintro _ ⟨_, hc, hg⟩
  exact Supported.lower ht h hc hg

end ScheduleCollusion
