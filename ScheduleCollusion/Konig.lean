module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset

/-!
# König's theorem for finite bipartite graphs

Mathlib supplies Hall's marriage theorem. This module derives the bipartite
matching–cover theorem of König, absent from the pinned version of Mathlib.
We work with any finite relation so that either part can be empty, and give
the deficiency form of Hall's theorem separately.
-/

@[expose] public section

namespace ScheduleCollusion.Bipartite

open Finset
open scoped Classical

variable {A B : Type*} {R : A → B → Prop}

/-- A set of allowed pairs with no repeated left or right endpoint. -/
structure Matching (R : A → B → Prop) (M : Finset (A × B)) : Prop where
  allowed : ∀ p ∈ M, R p.1 p.2
  left : Set.InjOn Prod.fst (M : Set (A × B))
  right : Set.InjOn Prod.snd (M : Set (A × B))

/-- Every allowed pair meets the chosen left or right vertices. -/
def Cover (R : A → B → Prop) (X : Finset A) (Y : Finset B) : Prop :=
  ∀ a b, R a b → a ∈ X ∨ b ∈ Y

/-- A matching can charge each of its edges to a distinct covering vertex. -/
theorem weak {M : Finset (A × B)} {X : Finset A} {Y : Finset B}
    (hm : Matching R M) (hc : Cover R X Y) : M.card ≤ X.card + Y.card := by
  rw [← card_disjSum]
  let f : A × B → A ⊕ B := fun p ↦ if p.1 ∈ X then .inl p.1 else .inr p.2
  apply card_le_card_of_injOn f
  · intro p hp
    change f p ∈ X.disjSum Y
    by_cases ha : p.1 ∈ X
    · simp [f, ha]
    · simpa [f, ha] using (hc _ _ (hm.allowed p hp)).resolve_left ha
  · intro p hp q hq e
    by_cases ha : p.1 ∈ X <;> by_cases hb : q.1 ∈ X <;> simp [f, ha, hb] at e
    · exact hm.left hp hq e
    · exact hm.right hp hq e

variable [Fintype A] [Fintype B]

/-- Right neighbours of a set of left vertices. -/
noncomputable def neighbors (R : A → B → Prop) (S : Finset A) : Finset B :=
  S.biUnion fun a ↦ univ.filter (R a)

omit [Fintype A] in
/-- Membership in the neighbourhood is witnessed by an allowed pair. -/
theorem mem_neighbors {S : Finset A} {b : B} :
    b ∈ neighbors R S ↔ ∃ a ∈ S, R a b := by
  simp [neighbors]

/-- Hall's theorem with d possible unmatched vertices on the left. -/
theorem deficient (R : A → B → Prop) (d : ℕ)
    (h : ∀ S : Finset A, S.card ≤ (neighbors R S).card + d) :
    ∃ M, Matching R M ∧ Fintype.card A ≤ M.card + d := by
  let t := fun a ↦ (univ.filter (R a)).disjSum (univ : Finset (Fin d))
  have hall : ∀ S : Finset A, S.card ≤ (S.biUnion t).card := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    have sub : (neighbors R S).disjSum (univ : Finset (Fin d)) ⊆ S.biUnion t := by
      rintro (b | j) hb
      · obtain ⟨x, hx, hxb⟩ := mem_neighbors.mp (inl_mem_disjSum.mp hb)
        exact mem_biUnion.mpr ⟨x, hx, inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _, hxb⟩)⟩
      · exact mem_biUnion.mpr ⟨a, ha, inr_mem_disjSum.mpr (mem_univ j)⟩
    exact le_trans (by simpa using h S) (card_le_card sub)
  obtain ⟨f, hf, ht⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let M := univ.filter fun p : A × B ↦ f p.1 = .inl p.2
  have eq : ∀ p ∈ M, f p.1 = .inl p.2 := fun _ hp ↦ (mem_filter.mp hp).2
  refine ⟨M, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    have hh := ht p.1
    rw [eq p hp] at hh
    exact (mem_filter.mp (inl_mem_disjSum.mp hh)).2
  · intro p hp q hq e
    exact Prod.ext e (Sum.inl.inj ((eq p hp).symm.trans ((congrArg f e).trans (eq q hq))))
  · intro p hp q hq e
    exact Prod.ext (hf ((eq p hp).trans ((congrArg Sum.inl e).trans (eq q hq).symm))) e
  · have sub : Set.MapsTo f (↑(univ : Finset A))
        (↑((M.image Prod.snd).disjSum (univ : Finset (Fin d)))) := by
      intro a _
      change f a ∈ (M.image Prod.snd).disjSum (univ : Finset (Fin d))
      cases he : f a with
      | inr j => exact inr_mem_disjSum.mpr (mem_univ _)
      | inl b =>
        exact inl_mem_disjSum.mpr (mem_image.mpr
          ⟨(a, b), mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩)
    have le := card_le_card_of_injOn f sub hf.injOn
    rw [card_univ, card_disjSum, card_univ, Fintype.card_fin] at le
    exact le.trans (Nat.add_le_add_right card_image_le _)

/-- König's bipartite theorem, with witnesses attaining equality on both sides. -/
theorem konig (R : A → B → Prop) :
    ∃ (M : Finset (A × B)) (X : Finset A) (Y : Finset B),
      Matching R M ∧ Cover R X Y ∧ M.card = X.card + Y.card := by
  obtain ⟨S, hS⟩ := Finite.exists_min fun T : Finset A ↦ Tᶜ.card + (neighbors R T).card
  let d := S.card - (neighbors R S).card
  have hall : ∀ T : Finset A, T.card ≤ (neighbors R T).card + d := by
    intro T
    have := hS T
    have h₁ := card_compl_add_card S
    have h₂ := card_compl_add_card T
    unfold d
    omega
  obtain ⟨M, hM, hm⟩ := deficient R d hall
  have hc : Cover R Sᶜ (neighbors R S) := by
    intro a b hab
    by_cases ha : a ∈ S
    · exact .inr (mem_neighbors.mpr ⟨a, ha, hab⟩)
    · exact .inl (mem_compl.mpr ha)
  refine ⟨M, Sᶜ, neighbors R S, hM, hc, le_antisymm (weak hM hc) ?_⟩
  have h₀ := hS ∅
  simp [neighbors] at h₀
  have := card_compl_add_card S
  unfold d at hm
  change Sᶜ.card + (neighbors R S).card ≤ Fintype.card A at h₀
  omega

end ScheduleCollusion.Bipartite
