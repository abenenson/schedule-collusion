module

public import ScheduleCollusion.Packing
public import ScheduleCollusion.Sourceless

/-!
# One missing match

`two_le_K` proves the jump in the packing bound as soon as a match is omitted.
The argument uses only a sourceless reference and two nonadjacent heads.
-/

@[expose] public section

namespace ScheduleCollusion

open Finset Fractional

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
private theorem two_heads (T : Outcome G) (ht : Sourceless T) (hne : G ≠ ⊤) :
    ∃ i j x y, i ≠ j ∧ ¬G.Adj i j ∧ G.Adj x i ∧ G.Adj y j ∧ x ≠ y := by
  have missing : ¬ ∀ i j, i ≠ j → G.Adj i j := by
    intro h
    exact hne (top_unique (SimpleGraph.le_iff_adj.mpr fun i j hij ↦ h i j hij))
  push Not at missing
  obtain ⟨i, j, hij, hn⟩ := missing
  have loss (i : V) : ∃ x, T.beats x i := by
    by_contra! h
    exact ht i h
  obtain ⟨x, hx⟩ := loss i
  obtain ⟨y, hy⟩ := loss j
  by_cases e : x = y
  · subst y
    obtain ⟨z, hz⟩ := loss x
    by_cases ha : G.Adj i z
    · exact ⟨i, j, z, x, hij, hn, ha.symm, Outcome.scheduled hy, (Outcome.scheduled hz).ne⟩
    obtain ⟨w, hw⟩ := loss z
    have hiz : i ≠ z := by
      rintro rfl
      exact T.asymm hx hz
    have hxw : x ≠ w := by
      rintro rfl
      exact T.asymm hz hw
    exact ⟨i, z, x, w, hiz, ha, Outcome.scheduled hx, Outcome.scheduled hw, hxw⟩
  exact ⟨i, j, x, y, hij, hn, Outcome.scheduled hx, Outcome.scheduled hy, e⟩

/-- Realize two prescribed marked edges pointing into independent heads.
The outcome may have sources. -/
theorem mark_pair {i j x y : V} (hne : i ≠ j) (hn : ¬ G.Adj i j)
    (hx : G.Adj x i) (hy : G.Adj y j) :
    ∃ T : Outcome G, Mark T x i ∧ Mark T y j := by
  let R := fun a b ↦ G.Adj a b ∧
    ((b = i ∧ a = x) ∨ (b = j ∧ a = y) ∨ (a = i ∧ b ≠ x) ∨ (a = j ∧ b ≠ y))
  have ha : ∀ a b, R a b → ¬ R b a := by
    intro a b hab hba
    have ne := hab.1.ne
    have hn' : ¬ G.Adj j i := fun h ↦ hn h.symm
    unfold R at hab hba
    grind
  obtain ⟨T, ht⟩ := extend_orientation R ha (fun _ _ e ↦ e.1)
  refine ⟨T, ⟨ht _ _ ⟨hx, .inl ⟨rfl, rfl⟩⟩, ?_⟩, ⟨ht _ _ ⟨hy, .inr (.inl ⟨rfl, rfl⟩)⟩, ?_⟩⟩
  · intro a he
    by_contra h
    exact T.asymm he (ht _ _ ⟨(Outcome.scheduled he).symm, .inr (.inr (.inl ⟨rfl, h⟩))⟩)
  · intro a he
    by_contra h
    exact T.asymm he (ht _ _ ⟨(Outcome.scheduled he).symm, .inr (.inr (.inr ⟨rfl, h⟩))⟩)

/-- Every noncomplete schedule without tree components has packing weight at least two. -/
theorem two_le_K (h : NoTreeComponent G) (hne : G ≠ ⊤) : 2 ≤ K G := by
  classical
  obtain ⟨T, ht⟩ := h.sourceless
  obtain ⟨i, j, x, y, hij, hn, hx, hy, hxy⟩ := two_heads T ht hne
  obtain ⟨U, hi, hj⟩ := mark_pair hij hn hx hy
  obtain ⟨W, hw, sub⟩ := remove_sources h.sourceless U
  obtain ⟨w, p, hm, hp, _, _, eq⟩ := duality (marked W)
  have h₁ := hp.edge x i (sub (Or.inl hi))
  have h₂ := hp.edge y j (sub (Or.inl hj))
  have hxj : x ≠ j := fun e ↦ hn (e ▸ hx.symm)
  have hiy : i ≠ y := fun e ↦ hn (e.symm ▸ hy)
  have hd : Disjoint ({x, i} : Finset V) {y, j} := by
    simp [Ne.symm hxy, Ne.symm hxj, Ne.symm hiy, Ne.symm hij]
  refine le_trans ?_ ((K_attained h.sourceless).2 ⟨W, w, hw, hm, rfl⟩)
  rw [eq]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ ({x, i} ∪ {y, j}))
    (fun a _ _ ↦ hp.nonneg a))
  rw [sum_union hd, sum_pair hx.ne, sum_pair hy.ne]
  linarith

/-- One missing match forces a pair gain of at least one half off tree components. -/
theorem half_le_gain (h : NoTreeComponent G) (hne : G ≠ ⊤) {a : ℝ}
    (ha : a ∈ bounds G 2) : 1 / 2 ≤ a := by
  obtain ⟨r, hc, hg⟩ := ha
  have hk := two_le_K h hne
  have ht := packing_bound hc hg h.sourceless
  by_contra! hn
  nlinarith

end ScheduleCollusion
