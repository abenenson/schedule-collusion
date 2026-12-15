module

public import TournamentCollusion.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin

/-!
# Manipulation on a fixed schedule

Outcomes orient a finite simple graph from winners to losers. A source is unbeaten.
A coalition may change any subset of its internal results. In particular, a player
can share in a coalition's gain without having changed any match.

`pairGain_iff` identifies the two-player problem with the single-reversal problem.
`completeEquiv` specializes outcomes to the round-robin model.
-/

@[expose] public section

namespace ScheduleCollusion

variable {V : Type*} {G : SimpleGraph V}

/-- An orientation of exactly the scheduled matches. -/
@[ext] structure Outcome (G : SimpleGraph V) where
  beats : V → V → Prop
  asymm : ∀ {i j}, beats i j → ¬ beats j i
  adj : ∀ {i j}, G.Adj i j ↔ beats i j ∨ beats j i

/-- An unbeaten player. -/
def IsSource (T : Outcome G) (i : V) := ∀ j, ¬ T.beats j i

/-- No player is unbeaten. -/
def Sourceless (T : Outcome G) := ∀ i, ¬ IsSource T i

/-- Player i is unbeaten and everyone else has lost. -/
def UniqueSource (T : Outcome G) (i : V) :=
  IsSource T i ∧ ∀ j, IsSource T j → j = i

/-- The sole loss of j is to i. -/
def Mark (T : Outcome G) (i j : V) :=
  T.beats i j ∧ ∀ a, T.beats a j → a = i

/-- Every reversed match has both endpoints inside S. -/
def Internal (T U : Outcome G) (S : Finset V) :=
  ∀ i j, T.beats i j → U.beats j i → i ∈ S ∧ j ∈ S

/-- The match i → j is reversed, and no other result changes. -/
def Flip (T U : Outcome G) (i j : V) :=
  T.beats i j ∧ U.beats j i ∧
    ∀ a b, T.beats a b → U.beats b a → a = i ∧ b = j

variable [Fintype V]

/-- A lottery over players for each outcome of the schedule. -/
structure Rule (G : SimpleGraph V) where
  p : Outcome G → V → ℝ
  nonneg : ∀ T i, 0 ≤ p T i
  sum_one : ∀ T, ∑ i, p T i = 1

/-- A sole source must win outright. Multiple sources impose no constraint. -/
def SourceConsistent (r : Rule G) : Prop :=
  ∀ T i, UniqueSource T i → r.p T i = 1

/-- No coalition of at most k players can gain more than a in joint probability. -/
def Gain (r : Rule G) (k : ℕ) (a : ℝ) : Prop :=
  ∀ T U (S : Finset V), S.card ≤ k → Internal T U S →
    ∑ i ∈ S, r.p U i ≤ (∑ i ∈ S, r.p T i) + a

/-- A nonnegative bound on the joint gain of two players reversing their match. -/
def PairGain (r : Rule G) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∀ T U i j, Flip T U i j →
    r.p U i + r.p U j ≤ r.p T i + r.p T j + a

/-- Throwing a single match cannot improve one's probability of winning. -/
def MonotoneRule (r : Rule G) : Prop :=
  ∀ T U i j, Flip T U i j → r.p U i ≤ r.p T i

/-- Attainable gain bounds for coalitions of at most k under the unique-source axiom. -/
def bounds (G : SimpleGraph V) (k : ℕ) : Set ℝ :=
  {a | ∃ r : Rule G, SourceConsistent r ∧ Gain r k a}

/-- Attainable upper bounds with the additional monotonicity constraint. -/
def monotoneBounds (G : SimpleGraph V) (k : ℕ) : Set ℝ :=
  {a | ∃ r : Rule G, SourceConsistent r ∧ MonotoneRule r ∧ Gain r k a}

variable {T U : Outcome G} {S : Finset V} {i j : V}

omit [Fintype V] in
/-- Every directed edge is a scheduled match. -/
theorem Outcome.scheduled (h : T.beats i j) : G.Adj i j := by
  exact T.adj.mpr (.inl h)

/-- Every schedule admits an orientation. -/
theorem exists_outcome (G : SimpleGraph V) : Nonempty (Outcome G) := by
  let e := Fintype.equivFin V
  refine ⟨fun i j ↦ G.Adj i j ∧ e i < e j, ?_, ?_⟩
  · exact fun h h' ↦ (not_lt_of_ge h.2.le) h'.2
  · intro i j
    constructor
    · intro h
      rcases lt_or_gt_of_ne (e.injective.ne h.ne) with hi | hj
      · exact .inl ⟨h, hi⟩
      · exact .inr ⟨h.symm, hj⟩
    · exact fun h ↦ h.elim And.left (fun p ↦ p.1.symm)

omit [Fintype V] in
/-- The direction of comparison of two outcomes is immaterial for internal changes. -/
theorem Internal.symm (h : Internal T U S) : Internal U T S := by
  exact fun i j hij hji ↦ (h j i hji hij).symm

omit [Fintype V] in
/-- Every change of outcome includes a reversed edge. -/
theorem exists_reversal (hne : T ≠ U) : ∃ i j, T.beats i j ∧ U.beats j i := by
  by_contra! h
  apply hne
  apply Outcome.ext
  funext i j
  apply propext
  constructor
  · intro hij
    exact (U.adj.mp (Outcome.scheduled hij)).resolve_right (h i j hij)
  · intro hij
    exact (T.adj.mp (Outcome.scheduled hij)).resolve_right fun hji ↦ h j i hji hij

omit [Fintype V] in
/-- Reading a reversal backwards exchanges the roles of winner and loser. -/
theorem Flip.symm (h : Flip T U i j) : Flip U T j i := by
  exact ⟨h.2.1, h.1, fun a b hab hba ↦ (h.2.2 b a hba hab).symm⟩

/-- Even when no match is played, the empty coalition gains zero. -/
theorem Gain.nonneg {r : Rule G} {k : ℕ} {a : ℝ} (h : Gain r k a) : 0 ≤ a := by
  obtain ⟨T⟩ := exists_outcome G
  simpa using h T T ∅ (by simp) (fun _ _ h₁ h₂ ↦ (T.asymm h₁ h₂).elim)

/-- Internal changes by at most two players are exactly the single-match test. -/
theorem pairGain_iff (r : Rule G) (a : ℝ) : PairGain r a ↔ Gain r 2 a := by
  classical
  constructor
  · rintro ⟨ha, h⟩ T U S hc hi
    by_cases he : T = U
    · subst U
      exact le_add_of_nonneg_right ha
    obtain ⟨i, j, hij, hji⟩ := exists_reversal he
    have hn := (Outcome.scheduled hij).ne
    obtain ⟨hiS, hjS⟩ := hi i j hij hji
    have eq : ({i, j} : Finset V) = S :=
      Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hiS (Finset.singleton_subset_iff.mpr hjS))
        (by rwa [Finset.card_pair hn])
    subst S
    rw [Finset.sum_pair hn, Finset.sum_pair hn]
    refine h T U i j ⟨hij, hji, ?_⟩
    intro x y hxy hyx
    have hm := hi x y hxy hyx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with ⟨rfl | rfl, rfl | rfl⟩
    · exact (T.asymm hxy hxy).elim
    · exact ⟨rfl, rfl⟩
    · exact (T.asymm hij hxy).elim
    · exact (T.asymm hxy hxy).elim
  · intro h
    refine ⟨h.nonneg, fun T U i j hf ↦ ?_⟩
    have hn := (Outcome.scheduled hf.1).ne
    have hi : Internal T U {i, j} := by
      intro x y hxy hyx
      obtain ⟨rfl, rfl⟩ := hf.2.2 x y hxy hyx
      simp
    simpa only [Finset.sum_pair hn] using h T U {i, j} (Finset.card_pair hn).le hi

/-- On a complete schedule the outcomes are precisely round-robin tournaments. -/
def completeEquiv (n : ℕ) :
    Outcome (⊤ : SimpleGraph (Fin n)) ≃ TournamentCollusion.Tournament n := by
  refine
    { toFun := fun T ↦ ⟨T.beats, T.asymm, fun h ↦ T.adj.mp h⟩
      invFun := fun T ↦ ⟨T.beats, T.asymm, ?_⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  intro i j
  rw [SimpleGraph.top_adj]
  refine ⟨T.complete, ?_⟩
  rintro h rfl
  exact h.elim (fun e ↦ T.asymm e e) fun e ↦ T.asymm e e

end ScheduleCollusion
