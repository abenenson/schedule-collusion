module

public import ScheduleCollusion.Model
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets

/-!
# Marked edges and removal of sources

A reversal out of a source preserves all undirected marks. Given a reference
orientation without sources, `remove_sources` uses this observation to eliminate
sources by reducing the number of disagreements with the reference.
-/

@[expose] public section

namespace ScheduleCollusion

variable {V : Type*} {G : SimpleGraph V} {T U : Outcome G} {i j a b : V}

/-- The undirected graph of matches lost by a player with exactly one loss. -/
def marked (T : Outcome G) : SimpleGraph V where
  Adj i j := Mark T i j ∨ Mark T j i
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := by
    constructor
    intro i h
    have e := (h.elim id id).1
    exact T.asymm e e

/-- A single scheduled result can always be reversed. -/
theorem exists_flip (h : T.beats i j) : ∃ U, Flip T U i j := by
  have ne := (Outcome.scheduled h).ne
  let R := fun a b ↦ (T.beats a b ∧ ¬(a = i ∧ b = j)) ∨ (a = j ∧ b = i)
  have ha : ∀ {a b}, R a b → ¬ R b a := by
    rintro a b (⟨hab, hn⟩ | ⟨rfl, rfl⟩) (⟨hba, hm⟩ | ⟨he, he'⟩)
    · exact T.asymm hab hba
    · exact hn ⟨he', he⟩
    · exact hm ⟨rfl, rfl⟩
    · exact ne he
  have adj : ∀ {a b}, G.Adj a b ↔ R a b ∨ R b a := by
    intro a b
    constructor
    · rw [T.adj]
      unfold R
      tauto
    · rintro ((⟨e, _⟩ | ⟨rfl, rfl⟩) | (⟨e, _⟩ | ⟨rfl, rfl⟩))
      · exact Outcome.scheduled e
      · exact (Outcome.scheduled h).symm
      · exact (Outcome.scheduled e).symm
      · exact Outcome.scheduled h
  refine ⟨⟨R, ha, adj⟩, h, .inr ⟨rfl, rfl⟩, ?_⟩
  rintro a b hab (⟨hba, _⟩ | ⟨rfl, rfl⟩)
  · exact (T.asymm hab hba).elim
  · exact ⟨rfl, rfl⟩

/-- Every other result persists across a reversal. -/
theorem Flip.keep (h : Flip T U i j) (hab : T.beats a b) (hne : a ≠ i ∨ b ≠ j) :
    U.beats a b := by
  refine (U.adj.mp (Outcome.scheduled hab)).resolve_right fun hba ↦ ?_
  obtain ⟨rfl, rfl⟩ := h.2.2 a b hab hba
  simp at hne

/-- A mark makes its head the sole source after reversal in a sourceless outcome. -/
theorem Mark.crown (hm : Mark T i j) (ht : Sourceless T) (hf : Flip T U i j) :
    UniqueSource U j := by
  constructor
  · intro b hb
    have he : b ≠ i := fun e ↦ U.asymm hf.2.1 (e ▸ hb)
    have ht' := hf.symm.keep hb (.inr (Outcome.scheduled hm.1).ne')
    exact he (hm.2 b ht')
  · intro b hb
    by_contra hn
    apply ht b
    exact fun c he ↦ hb c (hf.keep he (.inr hn))

/-- Reversing a match out of a source preserves the mark on that pair, if present,
and every other marked edge keeps the same head. -/
theorem Flip.preserves_marks (hf : Flip T U i j) (hi : IsSource T i) :
    marked T ≤ marked U := by
  have one : ∀ a b, Mark T a b → (marked U).Adj a b := by
    intro a b hm
    by_cases he : b = j
    · subst b
      obtain rfl := hm.2 i hf.1
      refine .inr ⟨hf.2.1, fun c hc ↦ ?_⟩
      by_contra hn
      exact hi c (hf.symm.keep hc (.inl hn))
    have hn : b ≠ i := fun e ↦ hi a (e ▸ hm.1)
    exact .inl ⟨hf.keep hm.1 (.inr he), fun c hc ↦ hm.2 c (hf.symm.keep hc (.inr hn))⟩
  intro a b hab
  exact hab.elim (one a b) (fun h ↦ (one b a h).symm)

variable [Fintype V]

instance : Finite (Outcome G) := by
  exact Finite.of_injective Outcome.beats fun _ _ h ↦ Outcome.ext h

/-- Given a sourceless reference, all sources can be removed while preserving the marks
as undirected edges. A mark can switch ends when its edge is reversed. -/
theorem remove_sources (h : ∃ T : Outcome G, Sourceless T) (T : Outcome G) :
    ∃ U : Outcome G, Sourceless U ∧ marked T ≤ marked U := by
  classical
  obtain ⟨R, hr⟩ := h
  let diff := fun U : Outcome G ↦
    Finset.univ.filter fun p : V × V ↦ U.beats p.1 p.2 ∧ R.beats p.2 p.1
  let C := {U : Outcome G // marked T ≤ marked U}
  have : Nonempty C := ⟨T, le_rfl⟩
  obtain ⟨⟨U, hu⟩, hmin⟩ := Finite.exists_min fun c : C ↦ (diff c.val).card
  refine ⟨U, ?_, hu⟩
  intro i hi
  obtain ⟨j, hj⟩ := not_forall.mp (hr i)
  have hji := not_not.mp hj
  have hij := (U.adj.mp (Outcome.scheduled hji).symm).resolve_right (hi j)
  obtain ⟨W, hf⟩ := exists_flip hij
  have sub : diff W ⊂ diff U := by
    constructor
    · intro p hp
      obtain ⟨hm, hab, hba⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨hm, ?_, hba⟩
      refine (U.adj.mp (Outcome.scheduled hab)).resolve_right fun e ↦ ?_
      obtain ⟨rfl, rfl⟩ := hf.2.2 _ _ e hab
      exact R.asymm hji hba
    · intro le
      have hw := le (show (i, j) ∈ diff U from
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hji⟩)
      exact W.asymm hf.2.1 (Finset.mem_filter.mp hw).2.1
  exact (Finset.card_lt_card sub).not_ge (hmin ⟨W, hu.trans (hf.preserves_marks hi)⟩)

end ScheduleCollusion
