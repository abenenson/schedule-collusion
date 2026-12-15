module

public import ScheduleCollusion.Ledger.Duality
public import ScheduleCollusion.Losses
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The crowning ledger

At a sourceless outcome any player can be made the sole source by
reversing all its losses. Its closed beater set is exactly the smallest
coalition that can do so. The ledger keeps all such sets of size at most k.
-/

@[expose] public section

noncomputable section
namespace ScheduleCollusion

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}

/-- The player i together with every player who beats i at T. -/
def closedBeaters (T : Outcome G) (i : V) : Finset V := insert i (beaters T i)

/-- Players whose closed beater sets have size at most k. -/
abbrev Eligible (T : Outcome G) (k : ℕ) := {i : V // (closedBeaters T i).card ≤ k}

/-- The hyperedges are the eligible closed beater sets, indexed by the players
they can crown. They are used in the packing problem only when T is sourceless. -/
def ledger (T : Outcome G) (k : ℕ) (e : Eligible T k) := closedBeaters T e.val

theorem ledger_nonempty (T : Outcome G) (k : ℕ) (e : Eligible T k) :
    (ledger T k e).Nonempty := by
  exact insert_nonempty _ _

/-- All fractional packing masses on sourceless outcomes, with zero included
so an empty family of outcomes has value zero. -/
def ledgerValues (G : SimpleGraph V) (k : ℕ) : Set ℝ :=
  {x | x = 0 ∨ ∃ (T : Outcome G) (w : Eligible T k → ℝ),
    Sourceless T ∧ Hypergraph.Packing (ledger T k) w ∧ ∑ e, w e = x}

/-- Maximum fractional packing mass of eligible closed beater sets among all
sourceless orientations. It is zero if there are none. See `ledger_attained`. -/
def Kk (G : SimpleGraph V) (k : ℕ) : ℝ := sSup (ledgerValues G k)

/-- The ledger maximum is attained. -/
theorem ledger_attained (G : SimpleGraph V) (k : ℕ) :
    IsGreatest (ledgerValues G k) (Kk G k) := by
  by_cases hs : ∃ T : Outcome G, Sourceless T
  · let C := {T : Outcome G // Sourceless T}
    have : Nonempty C := ⟨hs.choose, hs.choose_spec⟩
    have opt (c : C) := Hypergraph.greatest (ledger c.val k) (ledger_nonempty _ _)
    let w := fun c ↦ (opt c).choose
    obtain ⟨c, hc⟩ := Finite.exists_max (fun c ↦ ∑ e, w c e)
    have hm : IsGreatest (ledgerValues G k) (∑ e, w c e) := by
      refine ⟨.inr ⟨c.val, w c, c.property, (opt c).choose_spec.1, rfl⟩, ?_⟩
      rintro _ (rfl | ⟨T, v, ht, hv, rfl⟩)
      · exact sum_nonneg fun e _ ↦ (opt c).choose_spec.1.nonneg e
      · exact ((opt ⟨T, ht⟩).choose_spec.2 v hv).trans (hc ⟨T, ht⟩)
    rwa [Kk, hm.csSup_eq]
  have hm : IsGreatest (ledgerValues G k) 0 := by
    refine ⟨.inl rfl, ?_⟩
    rintro _ (rfl | ⟨T, _, ht, _⟩)
    · exact le_rfl
    · exact (hs ⟨T, ht⟩).elim
  rwa [Kk, hm.csSup_eq]

theorem Kk_le_card (G : SimpleGraph V) (k : ℕ) : Kk G k ≤ Fintype.card V := by
  rcases (ledger_attained G k).1 with h | ⟨T, w, _, hw, eq⟩
  · rw [h]
    positivity
  have hc : Hypergraph.Cover (ledger T k) (fun _ ↦ 1) := by
    refine ⟨fun _ ↦ zero_le_one, ?_⟩
    intro e
    simpa using (show (1 : ℝ) ≤ (ledger T k e).card by
      exact_mod_cast card_pos.mpr (ledger_nonempty _ _ _))
  rw [← eq]
  simpa using Hypergraph.weak hw hc

/-- A minimum cover at any one sourceless outcome costs at most the ledger maximum. -/
theorem ledger_cover {T : Outcome G} (ht : Sourceless T) (k : ℕ) :
    ∃ p, Hypergraph.Cover (ledger T k) p ∧ ∑ i, p i ≤ Kk G k := by
  obtain ⟨w, p, hw, hp, eq⟩ := Hypergraph.duality (ledger T k) (ledger_nonempty _ _)
  exact ⟨p, hp, (ledger_attained G k).2 (.inr ⟨T, w, ht, hw, eq⟩)⟩

/-- Flipping just the losses of i makes i the unique source. -/
theorem crown {T : Outcome G} (ht : Sourceless T) (i : V) :
    ∃ U, Internal T U (closedBeaters T i) ∧ UniqueSource U i := by
  let R := fun x y ↦ y ≠ i ∧ (T.beats x y ∨ (x = i ∧ T.beats y x))
  have ha : ∀ {x y}, R x y → ¬ R y x := by
    rintro x y ⟨hy, e | ⟨he, _⟩⟩ ⟨hx, f | ⟨hf, _⟩⟩
    · exact T.asymm e f
    · exact hy hf
    · exact hx he
    · exact hx he
  have either {x y} (e : T.beats x y) : R x y ∨ R y x := by
    by_cases h : y = i
    · exact .inr ⟨(Outcome.scheduled e).ne.trans_eq h, .inr ⟨h, e⟩⟩
    · exact .inl ⟨h, .inl e⟩
  have sub {x y} (h : R x y) : G.Adj x y :=
    h.2.elim Outcome.scheduled fun e ↦ (Outcome.scheduled e.2).symm
  let U : Outcome G := ⟨R, ha, fun {_ _} ↦
    ⟨fun e ↦ (T.adj.mp e).elim either (fun f ↦ (either f).symm),
      fun h ↦ h.elim sub (fun e ↦ (sub e).symm)⟩⟩
  refine ⟨U, ?_, fun j h ↦ h.1 rfl, ?_⟩
  · intro x y e f
    rcases f.2 with g | ⟨rfl, _⟩
    · exact (T.asymm e g).elim
    · exact ⟨mem_insert_of_mem (mem_beaters.mpr e), mem_insert_self _ _⟩
  · intro j hj
    by_contra ne
    exact ht j fun a e ↦ hj a ⟨ne, .inl e⟩

/-- Every eligible group must already hold at least one minus the gain bound. -/
theorem ledger_demand {T : Outcome G} {r : Rule G} {a : ℝ}
    (hc : SourceConsistent r) (hg : Gain r k a) (ht : Sourceless T) (e : Eligible T k) :
    1 - a ≤ ∑ i ∈ ledger T k e, r.p T i := by
  obtain ⟨U, hi, hu⟩ := crown ht e.val
  have h := hg T U (ledger T k e) e.property hi
  have le := single_le_sum (s := ledger T k e) (f := r.p U)
    (fun i _ ↦ r.nonneg U i) (show e.val ∈ ledger T k e from mem_insert_self _ _)
  rw [hc U e.val hu] at le
  linarith

/-- Packing these inequalities gives a necessary condition on the worst gain. -/
theorem ledger_bound {r : Rule G} {a : ℝ} (hc : SourceConsistent r) (hg : Gain r k a) :
    Kk G k * (1 - a) ≤ 1 := by
  rcases (ledger_attained G k).1 with h | ⟨T, w, ht, hw, eq⟩
  · simp [h]
  rw [← eq]
  exact (hw.bound (r.nonneg T) (ledger_demand hc hg ht)).trans_eq (r.sum_one T)

end ScheduleCollusion
end
