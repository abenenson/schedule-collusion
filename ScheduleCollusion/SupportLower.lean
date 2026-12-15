module

public import ScheduleCollusion.Support
public import ScheduleCollusion.Packing
public import ScheduleCollusion.Sourceless

/-!
# Realizing a support by marked edges

An independent set can be matched into its neighbours with at most `delta G`
exceptions. A disjoint union of induced cycles can be oriented simultaneously
with those pairs. The resulting marks force every cover to pay the support
score less the independent-set deficiency.
-/

@[expose] public section

namespace ScheduleCollusion

open Finset Bipartite
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {I C : Finset V}

/-- Distinct external beaters for all but at most the deficiency many independent heads. -/
theorem match_independent (hi : G.IsIndepSet I) :
    ∃ M : Finset (V × V), Matching (fun i j ↦ i ∈ I ∧ G.Adj i j) M ∧
      I.card ≤ M.card + delta G := by
  obtain ⟨_, _, _, hd⟩ := critical_set G
  let R := fun i j ↦ i ∈ I ∧ G.Adj i j
  have hall (S : Finset V) : S.card ≤ (neighbors R S).card + (Iᶜ.card + delta G) := by
    have hi' : G.IsIndepSet (S ∩ I : Finset V) :=
      hi.mono fun _ h ↦ (mem_inter.mp h).2
    have h₁ := hd (S ∩ I) hi'
    have h₂ : neighbors G.Adj (S ∩ I) ⊆ neighbors R S := by
      intro j hj
      obtain ⟨i, his, e⟩ := mem_neighbors.mp hj
      exact mem_neighbors.mpr ⟨i, (mem_inter.mp his).1, (mem_inter.mp his).2, e⟩
    have h₃ : S \ I ⊆ Iᶜ := fun _ h ↦ mem_compl.mpr (mem_sdiff.mp h).2
    have := card_le_card h₂
    have := card_le_card h₃
    have := card_sdiff_add_card_inter S I
    omega
  obtain ⟨M, hm, le⟩ := deficient R _ hall
  have := card_compl_add_card I
  exact ⟨M, hm, by omega⟩

/-- A prescription lists the exact incoming neighbours at the selected vertices.
Inside the selection it must already be an orientation. -/
theorem prescribe (A : Finset V) (P : V → V → Prop)
    (hs : ∀ i ∈ A, ∀ j, P i j → G.Adj j i)
    (hc : ∀ i ∈ A, ∀ j ∈ A, G.Adj i j → (P i j ↔ ¬ P j i)) :
    ∃ T : Outcome G, ∀ i ∈ A, ∀ j, T.beats j i ↔ P i j := by
  let R := fun i j ↦ (j ∈ A ∧ P j i) ∨ (i ∈ A ∧ G.Adj i j ∧ ¬ P i j)
  have ha : ∀ i j, R i j → ¬ R j i := by
    rintro i j (⟨hj, hp⟩ | ⟨hi, e, hn⟩) (⟨hi', hp'⟩ | ⟨hj', e', hn'⟩)
    · exact (hc i hi' j hj (hs j hj i hp)).mp hp' hp
    · exact hn' hp
    · exact hn hp'
    · exact hn ((hc i hi j hj' e).mpr hn')
  have hsub : ∀ i j, R i j → G.Adj i j := by
    rintro i j (⟨hj, hp⟩ | ⟨_, e, _⟩)
    · exact hs j hj i hp
    · exact e
  obtain ⟨T, ht⟩ := extend_orientation R ha hsub
  refine ⟨T, fun i hi j ↦ ⟨fun e ↦ ?_, fun hp ↦ ht j i (.inl ⟨hi, hp⟩)⟩⟩
  by_contra hn
  exact T.asymm e (ht i j (.inr ⟨hi, (Outcome.scheduled e).symm, hn⟩))

variable {M : Finset (V × V)} {f : V → V}

private theorem realize (hs : Support G I C) (hf : Cycles G C f)
    (hm : Matching (fun i j ↦ i ∈ I ∧ G.Adj i j) M) :
    ∃ T : Outcome G, (∀ p ∈ M, Mark T p.2 p.1) ∧ ∀ i ∈ C, Mark T (f i) i := by
  let P := fun i j ↦ (i, j) ∈ M ∨ (i ∈ C ∧ f i = j)
  have tails (i j : V) (h : (i, j) ∈ M) : j ∉ I ∪ C := by
    obtain ⟨hi, e⟩ := hm.allowed _ h
    intro hj
    rcases mem_union.mp hj with hj | hj
    · exact hs.independent hi hj e.ne e
    · exact hs.separated _ hi _ hj e
  have sub : ∀ i ∈ I ∪ C, ∀ j, P i j → G.Adj j i := by
    rintro i _ j (h | ⟨hi, rfl⟩)
    · exact (hm.allowed _ h).2.symm
    · exact (hf.adj _ hi).symm
  have consistent : ∀ i ∈ I ∪ C, ∀ j ∈ I ∪ C, G.Adj i j → (P i j ↔ ¬ P j i) := by
    intro i hi j hj e
    have hc (a b : V) (ha : a ∈ I ∪ C) (hb : b ∈ I ∪ C) (hab : G.Adj a b) : a ∈ C := by
      rcases mem_union.mp ha with ha | ha
      · rcases mem_union.mp hb with hb | hb
        · exact (hs.independent ha hb hab.ne hab).elim
        · exact (hs.separated _ ha _ hb hab).elim
      · exact ha
    have h₁ := hc i j hi hj e
    have h₂ := hc j i hj hi e.symm
    have a : (i, j) ∉ M := fun h ↦ tails _ _ h hj
    have b : (j, i) ∉ M := fun h ↦ tails _ _ h hi
    simp only [P, a, b, h₁, h₂, false_or, true_and]
    exact ⟨fun he he' ↦ hf.long i h₁ (by rw [he, he']),
      fun hn ↦ (hf.induced i h₁ j h₂ e).resolve_right hn⟩
  obtain ⟨T, ht⟩ := prescribe _ P sub consistent
  refine ⟨T, ?_, ?_⟩
  · rintro ⟨i, j⟩ hp
    have hi : i ∈ I := (hm.allowed _ hp).1
    have h := ht i (mem_union_left _ hi)
    refine ⟨(h j).mpr (.inl hp), fun a e ↦ ?_⟩
    rcases (h a).mp e with h' | ⟨hc, _⟩
    · exact congrArg Prod.snd (hm.left h' hp rfl)
    · exact (disjoint_left.mp hs.disjoint hi hc).elim
  · intro i hi
    have h := ht i (mem_union_right _ hi)
    refine ⟨(h _).mpr (.inr ⟨hi, rfl⟩), fun a e ↦ ?_⟩
    rcases (h a).mp e with h' | ⟨_, eq⟩
    · exact (disjoint_left.mp hs.disjoint (hm.allowed _ h').1 hi).elim
    · exact eq.symm

private theorem cover_cost (hs : Support G I C) (hf : Cycles G C f)
    (hm : Matching (fun i j ↦ i ∈ I ∧ G.Adj i j) M)
    (p : V → ℝ) (hp : ∀ i, 0 ≤ p i)
    (he : ∀ e ∈ M, 1 ≤ p e.1 + p e.2) (hc : ∀ i ∈ C, 1 ≤ p i + p (f i)) :
    (M.card : ℝ) + (C.card : ℝ) / 2 ≤ ∑ i, p i := by
  have dis : Disjoint (M.image Prod.fst) (M.image Prod.snd) := by
    refine disjoint_left.mpr ?_
    intro a ha hb
    obtain ⟨e, he, rfl⟩ := mem_image.mp ha
    obtain ⟨d, hd, eq⟩ := mem_image.mp hb
    obtain ⟨h₁, h₂⟩ := hm.allowed d hd
    have hj : d.2 ∈ I := eq.symm ▸ (hm.allowed e he).1
    exact hs.independent h₁ hj h₂.ne h₂
  have dc : Disjoint (M.image Prod.fst ∪ M.image Prod.snd) C := by
    refine disjoint_left.mpr ?_
    intro a ha hb
    rcases mem_union.mp ha with ha | ha
    · obtain ⟨e, he, rfl⟩ := mem_image.mp ha
      exact disjoint_left.mp hs.disjoint (hm.allowed _ he).1 hb
    · obtain ⟨e, he, rfl⟩ := mem_image.mp ha
      exact hs.separated _ (hm.allowed _ he).1 _ hb (hm.allowed _ he).2
  have m := sum_le_sum he
  have c := sum_le_sum hc
  have eq : C.image f = C := eq_of_subset_of_card_le
    (image_subset_iff.mpr hf.maps) (card_image_of_injOn hf.inj).ge
  have flipSum : ∑ i ∈ C, p (f i) = ∑ i ∈ C, p i := by
    rw [← sum_image hf.inj, eq]
  simp only [sum_const, nsmul_eq_mul, mul_one, sum_add_distrib, flipSum] at m c
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (subset_univ ((M.image Prod.fst ∪ M.image Prod.snd) ∪ C)) (fun i _ _ ↦ hp i))
  rw [sum_union dc, sum_union dis, sum_image hm.left, sum_image hm.right]
  linarith

/-- Any matching from the independent heads can be realized together with
all cycles of the support. -/
theorem matched_support_le_K (h : NoTreeComponent G) (hs : Support G I C)
    (hm : Matching (fun i j ↦ i ∈ I ∧ G.Adj i j) M) :
    (M.card : ℝ) + (C.card : ℝ) / 2 ≤ K G := by
  obtain ⟨f, hf⟩ := hs.cycles
  obtain ⟨T, ht, hc⟩ := realize hs hf hm
  obtain ⟨U, hu, sub⟩ := remove_sources h.sourceless T
  obtain ⟨w, p, hw, hp, _, _, eq⟩ := Fractional.duality (marked U)
  have cost := cover_cost hs hf hm p hp.nonneg
    (fun e he ↦ hp.edge _ _ (sub (Or.inr (ht e he))))
    (fun i hi ↦ hp.edge _ _ (sub (Or.inr (hc i hi))))
  refine le_trans ?_ ((K_attained h.sourceless).2 ⟨U, w, hu, hw, rfl⟩)
  exact cost.trans_eq eq.symm

/-- Every support, including one with even cycles, gives a packing lower bound. -/
theorem score_sub_delta_le_K (h : NoTreeComponent G) (hs : Support G I C) :
    score I C - delta G ≤ K G := by
  obtain ⟨M, hm, card⟩ := match_independent hs.independent
  have le := matched_support_le_K h hs hm
  have hcard : (I.card : ℝ) ≤ M.card + (delta G : ℝ) := by exact_mod_cast card
  unfold score
  linarith

/-- Lower half of the orientation-free formula. -/
theorem J_sub_delta_le_K (h : NoTreeComponent G) : J G - delta G ≤ K G := by
  obtain ⟨I, C, hs, _, eq⟩ := J_attained G
  rw [← eq]
  exact score_sub_delta_le_K h hs

end ScheduleCollusion
