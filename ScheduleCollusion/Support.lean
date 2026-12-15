module

public import ScheduleCollusion.Konig
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Induced supports and independent-set deficiency

The score `J` counts isolates once and vertices of odd cycles half. The
cycle successor is injective on a finite set, hence permutes that set.
`support_le_J` permits even cycles in a witness without changing the optimum.
The parameter `delta` measures the shortage of distinct neighbours of an
independent set.
-/

@[expose] public section

namespace ScheduleCollusion

open Finset Bipartite
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {I C : Finset V}

/-- There are no schedule edges between the two sets. -/
def Separated (G : SimpleGraph V) (A B : Finset V) :=
  ∀ i ∈ A, ∀ j ∈ B, ¬ G.Adj i j

/-- A successor permutation describing every edge of the induced subgraph on C.
Each orbit has at least three vertices and no chord. -/
structure Cycles (G : SimpleGraph V) (C : Finset V) (f : V → V) : Prop where
  maps : ∀ i ∈ C, f i ∈ C
  inj : Set.InjOn f (C : Set V)
  adj : ∀ i ∈ C, G.Adj i (f i)
  long : ∀ i ∈ C, f (f i) ≠ i
  induced : ∀ i ∈ C, ∀ j ∈ C, G.Adj i j → f i = j ∨ f j = i

/-- An induced union of isolates I and cycles C, temporarily allowing even cycles. -/
structure Support (G : SimpleGraph V) (I C : Finset V) : Prop where
  disjoint : Disjoint I C
  independent : G.IsIndepSet I
  separated : Separated G I C
  cycles : ∃ f, Cycles G C f

/-- A union of cycles has only odd components iff no nonempty union of its
components can be covered by two independent colour classes. -/
def OnlyOdd (G : SimpleGraph V) (C : Finset V) :=
  ∀ D ⊆ C, D.Nonempty → Separated G D (C \ D) →
    ∀ A B : Finset V, D = A ∪ B → G.IsIndepSet A → ¬ G.IsIndepSet B

/-- One point per isolate and half a point per cycle vertex. -/
def score (I C : Finset V) : ℝ := I.card + (C.card : ℝ) / 2

/-- Maximum score of an induced disjoint union of isolates and chordless odd cycles,
with no edges between parts. Each isolate scores one and each cycle vertex one half. -/
def J (G : SimpleGraph V) : ℝ :=
  sSup {a | ∃ I C, Support G I C ∧ OnlyOdd G C ∧ score I C = a}

/-- An independent set is a support with no cycle vertices. -/
theorem independent_support (h : G.IsIndepSet I) : Support G I ∅ := by
  refine ⟨by simp, h, ?_, id, ?_⟩
  · simp [Separated]
  · constructor <;> simp [Set.InjOn]

/-- A union of whole cycles can be removed without breaking the remaining ones. -/
theorem Cycles.remove {f : V → V} (hc : Cycles G C f) {D : Finset V}
    (hs : Separated G D (C \ D)) : Cycles G (C \ D) f := by
  have sub : C \ D ⊆ C := sdiff_subset
  refine ⟨?_, hc.inj.mono (show (↑(C \ D) : Set V) ⊆ ↑C from sub),
    fun i hi ↦ hc.adj i (sub hi), fun i hi ↦ hc.long i (sub hi),
    fun i hi j hj ↦ hc.induced i (sub hi) j (sub hj)⟩
  intro i hi
  exact mem_sdiff.mpr ⟨hc.maps i (sub hi), fun hf ↦ hs _ hf _ hi (hc.adj i (sub hi)).symm⟩

private theorem replace_part (h : Support G I C) {D A : Finset V}
    (hd : D ⊆ C) (hs : Separated G D (C \ D)) (ha : A ⊆ D) (hi : G.IsIndepSet A) :
    Support G (I ∪ A) (C \ D) := by
  obtain ⟨f, hf⟩ := h.cycles
  refine ⟨disjoint_left.mpr ?_, ?_, ?_, f, hf.remove hs⟩
  · intro i hi' hc
    rcases mem_union.mp hi' with h' | h'
    · exact disjoint_left.mp h.disjoint h' (mem_sdiff.mp hc).1
    · exact (mem_sdiff.mp hc).2 (ha h')
  · intro i h₁ j h₂ ne e
    rcases mem_union.mp h₁ with h₁ | h₁ <;> rcases mem_union.mp h₂ with h₂ | h₂
    · exact h.independent h₁ h₂ ne e
    · exact h.separated _ h₁ _ (hd (ha h₂)) e
    · exact h.separated _ h₂ _ (hd (ha h₁)) e.symm
    · exact hi h₁ h₂ ne e
  · intro i h₁ j h₂
    rcases mem_union.mp h₁ with h₁ | h₁
    · exact h.separated i h₁ j (mem_sdiff.mp h₂).1
    · exact hs i (ha h₁) j h₂

variable [Fintype V]

/-- Among maximum-score supports, one with fewest cycle vertices uses only odd cycles. -/
theorem optimal_support (G : SimpleGraph V) :
    ∃ I C, Support G I C ∧ OnlyOdd G C ∧
      ∀ A B, Support G A B → score A B ≤ score I C := by
  let S := {p : Finset V × Finset V // Support G p.1 p.2}
  have empty : G.IsIndepSet (∅ : Finset V) := by simp [SimpleGraph.IsIndepSet]
  have : Nonempty S := ⟨(∅, ∅), independent_support empty⟩
  let val := fun p : S ↦ score p.val.1 p.val.2
  obtain ⟨p, hp⟩ := Finite.exists_max val
  let Best := {q : S // val q = val p}
  have : Nonempty Best := ⟨p, rfl⟩
  obtain ⟨⟨⟨⟨I, C⟩, h⟩, he⟩, hmin⟩ := Finite.exists_min fun q : Best ↦ q.val.val.2.card
  change score I C = val p at he
  refine ⟨I, C, h, ?_, fun A B h' ↦ (hp ⟨(A, B), h'⟩).trans_eq he.symm⟩
  rintro D hd hn hs A B rfl ha hb
  have small (U : Finset V) (hu : U ⊆ A ∪ B) (hi : G.IsIndepSet U) :
      2 * U.card < (A ∪ B).card := by
    by_contra! le
    let q : S := ⟨(I ∪ U, C \ (A ∪ B)), replace_part h hd hs hu hi⟩
    have dis : Disjoint I U := disjoint_left.mpr fun _ h₁ h₂ ↦
      disjoint_left.mp h.disjoint h₁ (hd (hu h₂))
    have inc : val p ≤ val q := by
      rw [← he]
      change score I C ≤ score (I ∪ U) (C \ (A ∪ B))
      unfold score
      rw [card_union_of_disjoint dis, Nat.cast_add]
      have card := card_sdiff_add_card_eq_card hd
      have hl : ((A ∪ B).card : ℝ) ≤ 2 * U.card := by exact_mod_cast le
      have heq : ((C \ (A ∪ B)).card : ℝ) + (A ∪ B).card = C.card := by exact_mod_cast card
      linarith
    have lt := hmin ⟨q, le_antisymm (hp q) inc⟩
    change C.card ≤ (C \ (A ∪ B)).card at lt
    have := card_sdiff_add_card_eq_card hd
    have := card_pos.mpr hn
    omega
  have := small A subset_union_left ha
  have := small B subset_union_right hb
  have := card_union_le A B
  omega

omit [Fintype V] in
private theorem optimal_score_eq (h : Support G I C) (ho : OnlyOdd G C)
    (hm : ∀ A B, Support G A B → score A B ≤ score I C) : score I C = J G := by
  have mx : IsGreatest {a | ∃ I C, Support G I C ∧ OnlyOdd G C ∧ score I C = a}
      (score I C) := by
    refine ⟨⟨I, C, h, ho, rfl⟩, ?_⟩
    rintro _ ⟨A, B, ha, _, rfl⟩
    exact hm A B ha
  exact mx.csSup_eq.symm

/-- The defining maximum for J is attained. -/
theorem J_attained (G : SimpleGraph V) :
    ∃ I C, Support G I C ∧ OnlyOdd G C ∧ score I C = J G := by
  obtain ⟨I, C, h, ho, hm⟩ := optimal_support G
  exact ⟨I, C, h, ho, optimal_score_eq h ho hm⟩

/-- Allowing even components in a support gives the same maximum. -/
theorem support_le_J (h : Support G I C) : score I C ≤ J G := by
  obtain ⟨A, B, ha, ho, hm⟩ := optimal_support G
  exact (hm I C h).trans_eq (optimal_score_eq ha ho hm)

/-- Maximum of the number of independent vertices minus the number of their distinct
neighbours, including the empty set. Natural subtraction leaves this maximum unchanged. -/
def delta (G : SimpleGraph V) : ℕ :=
  sSup {d | ∃ X : Finset V, G.IsIndepSet X ∧ X.card - (neighbors G.Adj X).card = d}

/-- An independent set attaining the deficiency without truncated subtraction. -/
theorem critical_set (G : SimpleGraph V) :
    ∃ X : Finset V, G.IsIndepSet X ∧ X.card = (neighbors G.Adj X).card + delta G ∧
      ∀ A : Finset V, G.IsIndepSet A → A.card ≤ (neighbors G.Adj A).card + delta G := by
  let S := {X : Finset V // G.IsIndepSet X}
  have empty : G.IsIndepSet (∅ : Finset V) := by simp [SimpleGraph.IsIndepSet]
  have : Nonempty S := ⟨∅, empty⟩
  let d := fun X : Finset V ↦ X.card - (neighbors G.Adj X).card
  obtain ⟨⟨X, hx⟩, hm⟩ := Finite.exists_max fun x : S ↦ d x.val
  have mx : IsGreatest {k | ∃ X : Finset V, G.IsIndepSet X ∧ d X = k} (d X) := by
    refine ⟨⟨X, hx, rfl⟩, ?_⟩
    rintro _ ⟨A, ha, rfl⟩
    exact hm ⟨A, ha⟩
  have eq : delta G = d X := mx.csSup_eq
  have le (A : Finset V) (ha : G.IsIndepSet A) :
      A.card ≤ (neighbors G.Adj A).card + delta G := by
    have k : d A ≤ d X := hm ⟨A, ha⟩
    unfold d at k eq
    omega
  by_cases hl : (neighbors G.Adj X).card ≤ X.card
  · exact ⟨X, hx, by rw [eq]; exact (Nat.add_sub_of_le hl).symm, le⟩
  · have h₀ : delta G = 0 := eq.trans (Nat.sub_eq_zero_of_le (le_of_not_ge hl))
    exact ⟨∅, empty, by simp [neighbors, h₀], le⟩

end
end ScheduleCollusion
