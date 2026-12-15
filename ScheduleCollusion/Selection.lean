module

public import ScheduleCollusion.Support
public import ScheduleCollusion.Model
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Capped payments and selections of one-loss heads

`Units` records payments in the unit interval with prescribed support.
`Selection` records an induced support whose vertices have their unique
losses inside the current domain. Adding heads with external beaters
preserves this invariant and adds one point for each new isolate.
-/

@[expose] public section

namespace ScheduleCollusion

open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {T : Outcome G} {S D A I C : Finset V}
variable {p : V → ℝ}

/-- Payments between zero and one vanishing off S. -/
structure Units (S : Finset V) (p : V → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  cap : ∀ i, p i ≤ 1
  off : ∀ i, i ∉ S → p i = 0

/-- Pay the vertices of A one unit each and retain the remaining payments. -/
def payOn (A : Finset V) (p : V → ℝ) (i : V) : ℝ := if i ∈ A then 1 else p i

/-- The support may be enlarged. -/
theorem Units.mono (hp : Units D p) (hd : D ⊆ S) : Units S p := by
  exact ⟨hp.nonneg, hp.cap, fun i hi ↦ hp.off i fun h ↦ hi (hd h)⟩

/-- Inserting unit payments preserves both caps. -/
theorem Units.pay (hp : Units D p) (hd : D ⊆ S) (ha : A ⊆ S) :
    Units S (payOn A p) := by
  constructor
  · intro i
    unfold payOn
    split
    · exact zero_le_one
    · exact hp.nonneg i
  · intro i
    unfold payOn
    split
    · exact le_rfl
    · exact hp.cap i
  · intro i hi
    rw [payOn, ite_eq_right (fun h ↦ hi (ha h))]
    exact (hp.mono hd).off i hi

/-- Inserting unit payments only increases every coordinate. -/
theorem Units.le_pay (hp : Units D p) (A : Finset V) (i : V) : p i ≤ payOn A p i := by
  unfold payOn
  split
  · exact hp.cap i
  · exact le_rfl

/-- One point per newly paid vertex when the old and new supports are disjoint. -/
theorem Units.sum_pay [Fintype V] (hp : Units D p) (hd : Disjoint A D) :
    ∑ i, payOn A p i = (A.card : ℝ) + ∑ i, p i := by
  have eq (i : V) : payOn A p i = (if i ∈ A then 1 else 0) + p i := by
    by_cases hi : i ∈ A
    · simp [payOn, hi, hp.off i (disjoint_left.mp hd hi)]
    · simp [payOn, hi]
  simp only [eq, sum_add_distrib, sum_boole]
  simp

/-- Adjoin independent vertices with no edges to the old support. -/
theorem Support.add (h : Support G I C) (hd : Disjoint A (I ∪ C))
    (hi : G.IsIndepSet A) (hs : Separated G A (I ∪ C)) : Support G (A ∪ I) C := by
  refine ⟨disjoint_left.mpr ?_, ?_, ?_, h.cycles⟩
  · intro i h₁ h₂
    rcases mem_union.mp h₁ with h₁ | h₁
    · exact disjoint_left.mp hd h₁ (mem_union_right _ h₂)
    · exact disjoint_left.mp h.disjoint h₁ h₂
  · intro i h₁ j h₂ ne e
    rcases mem_union.mp h₁ with h₁ | h₁ <;> rcases mem_union.mp h₂ with h₂ | h₂
    · exact hi h₁ h₂ ne e
    · exact hs _ h₁ _ (mem_union_left _ h₂) e
    · exact hs _ h₂ _ (mem_union_left _ h₁) e.symm
    · exact h.independent h₁ h₂ ne e
  · intro i h₁ j h₂
    rcases mem_union.mp h₁ with h₁ | h₁
    · exact hs _ h₁ j (mem_union_right _ h₂)
    · exact h.separated _ h₁ j h₂

/-- All selected vertices have a unique beater within S, counted in the full outcome. -/
structure Selection (T : Outcome G) (S I C : Finset V) : Prop extends Support G I C where
  sub : I ∪ C ⊆ S
  loss : ∀ i ∈ I ∪ C, ∃ j ∈ S, Mark T j i

/-- A selection remains valid on a larger domain. -/
theorem Selection.mono (h : Selection T D I C) (hd : D ⊆ S) : Selection T S I C := by
  refine ⟨h.toSupport, h.sub.trans hd, fun i hi ↦ ?_⟩
  obtain ⟨j, hj, hm⟩ := h.loss i hi
  exact ⟨j, hd hj, hm⟩

/-- New heads whose beaters lie outside the entire selection are isolates.
The old beaters must lie in D, which excludes the new heads. -/
theorem Selection.add_heads (h : Selection T D I C) (hd : D ⊆ S) (ha : A ⊆ S)
    (dis : Disjoint A D) (loss : ∀ i ∈ A, ∃ j ∈ S, j ∉ A ∪ D ∧ Mark T j i) :
    Selection T S (A ∪ I) C ∧ score (A ∪ I) C = A.card + score I C := by
  have no (i : V) (hi : i ∈ A) (j : V) (hj : j ∈ A ∪ D) : ¬ T.beats j i := by
    obtain ⟨a, _, hn, hm⟩ := loss i hi
    exact fun e ↦ hn (hm.2 _ e ▸ hj)
  have ind : G.IsIndepSet A := by
    intro i hi j hj _ e
    exact (T.adj.mp e).elim (no _ hj _ (mem_union_left _ hi))
      (no _ hi _ (mem_union_left _ hj))
  have sep : Separated G A (I ∪ C) := by
    intro i hi j hj e
    obtain ⟨a, haa, hm⟩ := h.loss _ hj
    rcases T.adj.mp e with e | e
    · exact disjoint_left.mp dis hi (hm.2 _ e ▸ haa)
    · exact no i hi j (mem_union_right _ (h.sub hj)) e
  have hdis : Disjoint A (I ∪ C) := dis.mono_right h.sub
  refine ⟨⟨h.toSupport.add hdis ind sep, ?_, ?_⟩, ?_⟩
  · rw [union_assoc]
    exact union_subset ha (h.sub.trans hd)
  · intro i hi
    rw [union_assoc] at hi
    rcases mem_union.mp hi with hi | hi
    · obtain ⟨a, haa, _, hm⟩ := loss i hi
      exact ⟨a, haa, hm⟩
    · exact (h.mono hd).loss i hi
  · rw [score, score, card_union_of_disjoint (hdis.mono_right subset_union_left),
      Nat.cast_add, add_assoc]

end
end ScheduleCollusion
