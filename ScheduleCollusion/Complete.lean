module

public import ScheduleCollusion.Packing
public import ScheduleCollusion.Sourceless
public import TournamentCollusion.Frontier

/-!
# Complete schedules

The sharp additive bound of Schneider, Schvartzman and Weinberg is one third.
We use the random deletion rule from tournament-collusion v1.0.0 to attain it.
A dominating directed triangle shows that `K_complete` is exactly three halves.
-/

@[expose] public section

namespace ScheduleCollusion

open Fractional Finset

variable {V : Type*} [Fintype V]

private def relabel {n : ℕ} (e : V ≃ Fin n) (T : Outcome (⊤ : SimpleGraph V)) :
    TournamentCollusion.Tournament n := by
  refine completeEquiv n ⟨fun i j ↦ T.beats (e.symm i) (e.symm j), ?_, ?_⟩
  · exact fun h ↦ T.asymm h
  · intro i j
    rw [← T.adj, SimpleGraph.top_adj, SimpleGraph.top_adj, ne_eq, ne_eq, e.symm.injective.eq_iff]

omit [Fintype V] in
private theorem relabel_adjacent {n : ℕ} (e : V ≃ Fin n)
    {T U : Outcome (⊤ : SimpleGraph V)} {i j : V} (h : Flip T U i j) :
    TournamentCollusion.Adjacent (relabel e T) (relabel e U) (e i) (e j) := by
  refine ⟨e.injective.ne (Outcome.scheduled h.1).ne, ?_⟩
  intro a b hab hba
  change T.beats (e.symm a) (e.symm b) ↔ U.beats (e.symm a) (e.symm b)
  constructor
  · intro he
    apply h.keep he
    simpa only [ne_eq, Equiv.symm_apply_eq] using hab
  · intro he
    apply h.symm.keep he
    simpa only [ne_eq, Equiv.symm_apply_eq] using hba

/-- The random deletion rule of tournament-collusion v1.0.0 realizes the
Schneider–Schvartzman–Weinberg guarantee monotonically on any nonempty finite field. -/
theorem complete_upper [Nonempty V] :
    (1 / 3 : ℝ) ∈ monotoneBounds (⊤ : SimpleGraph V) 2 := by
  let e := Fintype.equivFin V
  obtain ⟨r, _, hm, hc, _, hr, _⟩ :=
    TournamentCollusion.deletion_simultaneous (Fintype.card_pos (α := V))
  let q : Rule (⊤ : SimpleGraph V) :=
    { p := fun T i ↦ r.p (relabel e T) (e i)
      nonneg := fun T i ↦ r.nonneg _ _
      sum_one := fun T ↦ (e.sum_comp _).trans (r.sum_one (relabel e T)) }
  refine ⟨q, ?_, ?_, (pairGain_iff q _).mp ⟨by norm_num, ?_⟩⟩
  · intro T i hi
    apply hc
    intro j hj
    change T.beats (e.symm (e i)) (e.symm j)
    rw [e.symm_apply_apply]
    exact (T.adj.mp (show i ≠ e.symm j from
      fun he ↦ hj (by rw [he, e.apply_symm_apply]))).resolve_right (hi.1 _)
  · intro T U i j h
    apply hm _ _ _ _ (relabel_adjacent e h)
    change T.beats (e.symm (e i)) (e.symm (e j))
    simpa using h.1
  · intro T U i j h
    have hs := TournamentCollusion.additive_of_ratio r hr _ _ _ _ (relabel_adjacent e h)
    simpa only [zero_mul, add_zero] using hs

private theorem triangle (hn : 3 ≤ Fintype.card V) :
    ∃ (T : Outcome (⊤ : SimpleGraph V)) (i j k : V),
      Sourceless T ∧ Mark T i j ∧ Mark T j k ∧ Mark T k i := by
  obtain ⟨e⟩ : Nonempty (Fin 3 ↪ V) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn)
  let i := e 0
  let j := e 1
  let k := e 2
  have hij : i ≠ j := e.injective.ne (by decide)
  have hjk : j ≠ k := e.injective.ne (by decide)
  have hki : k ≠ i := e.injective.ne (by decide)
  let R := fun a b ↦ (a = i ∧ b ≠ i ∧ b ≠ k) ∨ (a = j ∧ b ≠ j ∧ b ≠ i) ∨
    (a = k ∧ b ≠ k ∧ b ≠ j)
  have ha : ∀ a b, R a b → ¬ R b a := by unfold R; grind
  have hs : ∀ a b, R a b → (⊤ : SimpleGraph V).Adj a b := by
    simp only [SimpleGraph.top_adj, R]
    grind
  obtain ⟨T, ht⟩ := extend_orientation R ha hs
  have mark (a b : V) (hab : R a b) (hb : ∀ c, c ≠ b → c ≠ a → R b c) :
      Mark T a b := by
    refine ⟨ht _ _ hab, fun c h ↦ ?_⟩
    by_contra hn
    exact T.asymm h (ht _ _ (hb c (Outcome.scheduled h).ne hn))
  refine ⟨T, i, j, k, ?_, mark i j ?_ ?_, mark j k ?_ ?_, mark k i ?_ ?_⟩
  · intro a h
    by_cases hi : a = i
    · exact h k (ht _ _ (by unfold R; grind))
    by_cases hk : a = k
    · exact h j (ht _ _ (by unfold R; grind))
    exact h i (ht _ _ (.inl ⟨rfl, hi, hk⟩))
  all_goals unfold R; grind

/-- On the complete schedule a dominating triangle maximizes the fractional packing. -/
theorem K_complete (hn : 3 ≤ Fintype.card V) : K (⊤ : SimpleGraph V) = 3 / 2 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨T, i, j, k, ht, hi, hj, hk⟩ := triangle hn
  obtain ⟨r, hc, _, hg⟩ := complete_upper (V := V)
  have hs : ∃ T : Outcome (⊤ : SimpleGraph V), Sourceless T := ⟨T, ht⟩
  apply le_antisymm
  · linarith [packing_bound hc hg hs]
  obtain ⟨w, p, hm, hp, _, _, eq⟩ := duality (marked T)
  have h₁ := hp.edge i j (Or.inl hi)
  have h₂ := hp.edge j k (Or.inl hj)
  have h₃ := hp.edge k i (Or.inl hk)
  have hi' : i ∉ ({j, k} : Finset V) := by
    simp [(Outcome.scheduled hi.1).ne, (Outcome.scheduled hk.1).ne']
  refine le_trans ?_ ((K_attained hs).2 ⟨T, w, ht, hm, rfl⟩)
  rw [eq]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ {i, j, k})
    (fun a _ _ ↦ hp.nonneg a))
  rw [sum_insert hi', sum_pair (Outcome.scheduled hj.1).ne]
  linarith

/-- The sharp pair bound of Schneider, Schvartzman and Weinberg on complete schedules. -/
theorem alpha_complete (hn : 3 ≤ Fintype.card V) :
    IsLeast (bounds (⊤ : SimpleGraph V) 2) (1 / 3) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r, hc, _, hg⟩ := complete_upper (V := V)
  refine ⟨⟨r, hc, hg⟩, ?_⟩
  rintro a ⟨q, hq, ha⟩
  obtain ⟨T, _, _, _, ht, _⟩ := triangle hn
  have he := packing_bound hq ha ⟨T, ht⟩
  rw [K_complete hn] at he
  linarith

/-- The same optimum under monotonicity, witnessed by random deletion. -/
theorem alpha_complete_monotone (hn : 3 ≤ Fintype.card V) :
    IsLeast (monotoneBounds (⊤ : SimpleGraph V) 2) (1 / 3) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨complete_upper, ?_⟩
  rintro a ⟨q, hq, _, hg⟩
  exact (alpha_complete hn).2 ⟨q, hq, hg⟩

end ScheduleCollusion
