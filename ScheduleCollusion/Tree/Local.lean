module

public import ScheduleCollusion.Losses
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Local rules on induced subtrees

The input is an orientation of the ambient graph. Stability makes the rule
insensitive to every match outside the subtree. Inside, every edge sum
survives reversal. Only payments in the specified vertex set are used.
-/

@[expose] public section

noncomputable section
namespace ScheduleCollusion.Tree

open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {A : Finset V} {i : V}

/-- Unbeaten in the induced schedule on A. -/
def SourceOn (T : Outcome G) (A : Finset V) (i : V) : Prop :=
  i ∈ A ∧ ∀ j ∈ A, ¬ T.beats j i

/-- The only unbeaten player in the induced schedule on A. -/
def UniqueOn (T : Outcome G) (A : Finset V) (i : V) : Prop :=
  SourceOn T A i ∧ ∀ j, SourceOn T A j → j = i

/-- Reversal invariance for a measure supported on the local schedule. -/
structure Stable (G : SimpleGraph V) (A : Finset V) (p : Outcome G → V → ℝ) : Prop where
  nonneg : ∀ T, ∀ i ∈ A, 0 ≤ p T i
  flip : ∀ {T U i j}, Flip T U i j → i ∈ A → j ∈ A → p T i + p T j = p U i + p U j
  fixed : ∀ {T U i j}, Flip T U i j → (i ∉ A ∨ j ∉ A) → p T = p U

/-- A lottery preserving edge sums and electing any unique local source. -/
structure LocalRule (G : SimpleGraph V) (A : Finset V) where
  p : Outcome G → V → ℝ
  stable : Stable G A p
  total : ∀ T, ∑ i ∈ A, p T i = 1
  forced : ∀ {T i}, UniqueOn T A i → p T i = 1

/-- The induced schedule admits a zero-gain rule. -/
def ZeroOn (G : SimpleGraph V) (A : Finset V) : Prop := Nonempty (LocalRule G A)

/-- A zero rule with a stable second measure that pays nothing at the root
and whose mass complements the root probability. -/
def Joinable (G : SimpleGraph V) (A : Finset V) (r : V) : Prop :=
  ∃ P : LocalRule G A, ∃ H : Outcome G → V → ℝ, Stable G A H ∧
    (∀ T, H T r = 0) ∧ (∀ T, ∑ i ∈ A, H T i = 1 - P.p T r)

theorem LocalRule.le_one (P : LocalRule G A) (T : Outcome G) (hi : i ∈ A) :
    P.p T i ≤ 1 := by
  exact (single_le_sum (P.stable.nonneg T) hi).trans_eq (P.total T)

theorem source_on (ht : G.IsAcyclic) (T : Outcome G) (ha : A.Nonempty) :
    ∃ i, SourceOn T A i := by
  let U : Outcome (G.induce (A : Set V)) :=
    ⟨fun x y ↦ T.beats x y, T.asymm, T.adj⟩
  obtain ⟨i, hi⟩ := ha
  have : Nonempty ↥(A : Set V) := ⟨i, hi⟩
  by_contra! hn
  have hl (x : ↥(A : Set V)) (_ : x ∈ univ) : 1 ≤ (beaters U x).card := by
    apply Nat.pos_of_ne_zero
    exact fun h ↦ hn x ⟨x.property, fun y hy ↦ zero_losses.mp h ⟨y, hy⟩⟩
  have he := sum_le_sum hl
  rw [total_losses, sum_const, card_univ, smul_eq_mul, mul_one] at he
  have hb := (ht.induce (A : Set V)).ncard_edgeSet_add_one_le_card
  rw [Nat.card_eq_fintype_card] at hb
  omega

theorem singleton (G : SimpleGraph V) (r : V) : ZeroOn G {r} := by
  exact ⟨fun _ _ ↦ 1, ⟨fun _ _ _ ↦ zero_le_one,
    fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩, fun _ ↦ by simp, fun _ ↦ rfl⟩

/-- A zero rule on the full set attains the least possible pair gain. -/
theorem ZeroOn.optimum [Fintype V] (h : ZeroOn G univ) : IsLeast (bounds G 2) 0 := by
  obtain ⟨P⟩ := h
  let r : Rule G := ⟨P.p, fun T i ↦ P.stable.nonneg T i (mem_univ i), P.total⟩
  refine ⟨⟨r, ?_, (pairGain_iff _ _).mp ⟨le_rfl, ?_⟩⟩, ?_⟩
  · intro T i hi
    exact P.forced ⟨⟨mem_univ _, fun j _ ↦ hi.1 j⟩,
      fun j h ↦ hi.2 j (fun a ↦ h.2 a (mem_univ _))⟩
  · intro T U i j hf
    rw [add_zero]
    exact (P.stable.flip hf (mem_univ _) (mem_univ _)).symm.le
  · rintro _ ⟨_, _, hg⟩
    exact hg.nonneg

end ScheduleCollusion.Tree
end
