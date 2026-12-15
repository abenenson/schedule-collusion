module

public import ScheduleCollusion.Transport
public import ScheduleCollusion.Ledger.Model
public import ScheduleCollusion.Sourceless
public import TournamentCollusion.Walk

/-!
# Triples on complete schedules

The regular five of Schneider, Schvartzman and Weinberg saturates the ledger.
The walk rule of tournament-collusion v1.0.0 attains the bound monotonically.
-/

@[expose] public section

namespace ScheduleCollusion

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V]

private theorem walk_upper (n : ℕ) [NeZero n] :
    (2 / 5 : ℝ) ∈ monotoneBounds (⊤ : SimpleGraph (Fin n)) 3 := by
  let r := TournamentCollusion.walkRule (n := n)
  let e := completeEquiv n
  let q : Rule (⊤ : SimpleGraph (Fin n)) :=
    ⟨fun T ↦ r.p (e T), fun T ↦ r.nonneg (e T), fun T ↦ r.sum_one (e T)⟩
  obtain ⟨_, hm, hc, _⟩ := TournamentCollusion.walk_all.2 n
  refine ⟨q, ?_, ?_, ?_⟩
  · intro T i hi
    apply hc
    intro j hj
    exact (T.adj.mp (show i ≠ j from hj.symm)).resolve_right (hi.1 j)
  · intro T U i j h
    apply hm (e T) (e U) i j _ h.1
    exact ⟨(Outcome.scheduled h.1).ne, fun _ _ h₁ h₂ ↦
      ⟨fun b ↦ h.keep b h₁, fun b ↦ h.symm.keep b h₂⟩⟩
  · intro T U S hs h
    apply TournamentCollusion.walk_triple (e T) (e U) S hs
    intro i j hout
    have no : ¬ (i ∈ S ∧ j ∈ S) := fun hi ↦ hout.elim (· hi.1) (· hi.2)
    exact ⟨fun b ↦ (U.adj.mp (Outcome.scheduled (T := T) b)).resolve_right
      fun c ↦ no (h i j b c), fun b ↦ (T.adj.mp (Outcome.scheduled (T := U) b)).resolve_right
      fun c ↦ no (h.symm i j b c)⟩

private theorem complete_triple_upper (hn : 5 ≤ Fintype.card V) :
    (2 / 5 : ℝ) ∈ monotoneBounds (⊤ : SimpleGraph V) 3 := by
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  let e : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))) :=
    ⟨Fintype.equivFin V, by simp⟩
  rw [monotoneBounds_congr e]
  exact walk_upper _

private theorem five (hn : 5 ≤ Fintype.card V) : 5 / 3 ≤ Kk (⊤ : SimpleGraph V) 3 := by
  obtain ⟨e⟩ : Nonempty (Fin 5 ↪ V) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn)
  let L := fun i : Fin 5 ↦ ({e i, e (i+1), e (i+2)} : Finset V)
  let R := fun x y ↦ ∃ i, x = e i ∧ y ∉ L i
  have ha : ∀ x y, R x y → ¬ R y x := by
    rintro _ _ ⟨i, rfl, hi⟩ ⟨j, rfl, hj⟩
    simp only [L, mem_insert, mem_singleton, e.injective.eq_iff] at hi hj
    exact (show ∀ i j : Fin 5, ¬ (j = i ∨ j = i+1 ∨ j = i+2) →
      ¬ (i = j ∨ i = j+1 ∨ i = j+2) → False by decide) i j hi hj
  obtain ⟨T, h⟩ := extend_orientation (G := ⊤) R ha
    (fun x y hx ↦ by rintro rfl; exact ha x x hx hx)
  have hs : Sourceless T := by
    intro x hx
    have hall (i : Fin 5) : x ∈ L i := by
      by_contra he
      exact hx (e i) (h _ _ ⟨i, rfl, he⟩)
    obtain ⟨i, rfl⟩ : ∃ i, x = e i := by
      have a := hall 0
      simp only [L, mem_insert, mem_singleton] at a
      rcases a with a | a | a <;> exact ⟨_, a⟩
    have a := hall (i+1)
    simp only [L, mem_insert, mem_singleton, e.injective.eq_iff] at a
    exact (show ∀ i : Fin 5, ¬ (i = i+1 ∨ i = i+1+1 ∨ i = i+1+2) by decide) i a
  obtain ⟨p, hp, le⟩ := ledger_cover hs 3
  have unit (i : Fin 5) : 1 ≤ p (e i) + p (e (i+1)) + p (e (i+2)) := by
    have sub : closedBeaters T (e i) ⊆ L i := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact mem_insert_self _ _
      by_contra he
      exact T.asymm (mem_beaters.mp hj) (h _ _ ⟨i, rfl, he⟩)
    have dis := (show ∀ i : Fin 5, i ≠ i+1 ∧ i ≠ i+2 ∧ i+1 ≠ i+2 by decide) i
    have a := e.injective.ne dis.1
    have b := e.injective.ne dis.2.1
    have c := e.injective.ne dis.2.2
    have sz : (L i).card = 3 := by simp [L, a, b, c]
    have u := (hp.edge ⟨e i, (card_le_card sub).trans sz.le⟩).trans
      (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ ↦ hp.nonneg j))
    simpa [L, a, b, c, add_assoc] using u
  have cap := (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.map e))
    (fun j _ _ ↦ hp.nonneg j)).trans le
  rw [sum_map, Fin.sum_univ_succ] at cap
  simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one, Finset.univ_eq_empty, sum_empty] at cap
  linarith! [unit 0, unit 1, unit 2, unit 3, unit 4]

/-- The regular five and the walk rule pin down the complete triple ledger. -/
theorem Kk_complete_three (hn : 5 ≤ Fintype.card V) : Kk (⊤ : SimpleGraph V) 3 = 5 / 3 := by
  obtain ⟨r, hc, _, hg⟩ := complete_triple_upper hn
  exact le_antisymm (by linarith [ledger_bound hc hg]) (five hn)

/-- Schneider, Schvartzman and Weinberg's triple lower bound is sharp even
under monotonicity, by the walk rule of tournament-collusion v1.0.0. -/
theorem alpha_complete_triples (hn : 5 ≤ Fintype.card V) :
    IsLeast (bounds (⊤ : SimpleGraph V) 3) (2 / 5) ∧
    IsLeast (monotoneBounds (⊤ : SimpleGraph V) 3) (2 / 5) := by
  have hu := complete_triple_upper hn
  obtain ⟨r, hc, _, hg⟩ := complete_triple_upper hn
  have lo : ∀ g ∈ bounds (⊤ : SimpleGraph V) 3, 2 / 5 ≤ g := by
    rintro g ⟨q, hq, h⟩
    have le := ledger_bound hq h
    rw [Kk_complete_three hn] at le
    linarith
  exact ⟨⟨⟨r, hc, hg⟩, fun {_} ↦ lo _⟩, hu, fun {_} ⟨q, hq, _, h⟩ ↦ lo _ ⟨q, hq, h⟩⟩

end ScheduleCollusion
