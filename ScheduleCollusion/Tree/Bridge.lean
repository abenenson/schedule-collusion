module

public import ScheduleCollusion.Tree.Local

/-!
# Composition across a bridge

When u beats v the lottery on u's side runs with probability equal to the
other rule's payment at v. The fallback winner lies on u's side away from u.
Thus the bridge endpoints share the same product in either direction.
-/

@[expose] public section

noncomputable section
namespace ScheduleCollusion.Tree

open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {A B : Finset V} {T U : Outcome G}
  {u v x i j : V} {P : LocalRule G A} {Q : LocalRule G B}

private theorem fallback (u : V) (ha : 2 ≤ A.card) : ∃ x ∈ A, x ≠ u := by
  obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp ha
  by_cases e : b = u
  · exact ⟨a, ha, e ▸ ne⟩
  exact ⟨b, hb, e⟩

private def bank (P : LocalRule G A) (Q : LocalRule G B) (x v : V) (T : Outcome G)
    (i : V) : ℝ :=
  if i ∈ A then Q.p T v * P.p T i + (if i = x then 1 - Q.p T v else 0) else 0

private theorem bank_nonneg (P : LocalRule G A) (Q : LocalRule G B) (x : V)
    (hv : v ∈ B) (T : Outcome G) (i : V) : 0 ≤ bank P Q x v T i := by
  unfold bank
  split
  · rename_i hi
    apply add_nonneg (mul_nonneg (Q.stable.nonneg T v hv) (P.stable.nonneg T i hi))
    split
    · exact sub_nonneg.mpr (Q.le_one T hv)
    exact le_rfl
  exact le_rfl

private theorem bank_total (P : LocalRule G A) (Q : LocalRule G B) (v : V) (T : Outcome G)
    (hx : x ∈ A) : ∑ i ∈ A ∪ B, bank P Q x v T i = 1 := by
  unfold bank
  rw [← sum_filter, show (A ∪ B).filter (· ∈ A) = A by ext; simp,
    sum_add_distrib, ← mul_sum, P.total, sum_ite_eq', ite_eq_left hx]
  ring

private theorem bank_flip (P : LocalRule G A) (Q : LocalRule G B) (x : V)
    (hd : Disjoint A B) (hc : ∀ i ∈ A, ∀ j ∈ B, G.Adj i j → i = u ∧ j = v)
    (hf : Flip T U i j) (hi : i ∈ A ∪ B) (hj : j ∈ A ∪ B)
    (ht : T.beats u v) (hw : U.beats u v) :
    bank P Q x v T i + bank P Q x v T j = bank P Q x v U i + bank P Q x v U j := by
  have e := Outcome.scheduled hf.1
  rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
  · have hq := Q.stable.fixed hf (.inl (disjoint_left.mp hd hi))
    simp only [bank, hi, hj, ↓reduceIte, hq]
    rw [add_add_add_comm, ← mul_add, P.stable.flip hf hi hj, mul_add, add_add_add_comm]
  · obtain ⟨rfl, rfl⟩ := hc i hi j hj e
    exact (U.asymm hw hf.2.1).elim
  · obtain ⟨rfl, rfl⟩ := hc j hj i hi e.symm
    exact (T.asymm ht hf.1).elim
  · simp [bank, disjoint_left.mp hd.symm hi, disjoint_left.mp hd.symm hj]

private theorem bank_endpoint (P : LocalRule G A) (Q : LocalRule G B) (hu : u ∈ A)
    (hv : v ∈ B) (hd : Disjoint A B) (hx : x ≠ u) (T : Outcome G) :
    bank P Q x v T u + bank P Q x v T v = Q.p T v * P.p T u := by
  simp [bank, hu, disjoint_left.mp hd.symm hv, Ne.symm hx]

private theorem bank_forced (P : LocalRule G A) (Q : LocalRule G B) (x : V)
    (ht : G.IsAcyclic) (hu : u ∈ A) (hv : v ∈ B) (hd : Disjoint A B)
    (hc : ∀ i ∈ A, ∀ j ∈ B, G.Adj i j → i = u ∧ j = v)
    (hw : T.beats u v) (hs : UniqueOn T (A ∪ B) i) : bank P Q x v T i = 1 := by
  have only (j : V) (hj : SourceOn T A j) : j = i := by
    refine hs.2 j ⟨mem_union_left _ hj.1, ?_⟩
    intro a ha h
    rcases mem_union.mp ha with ha | ha
    · exact hj.2 a ha h
    obtain ⟨rfl, rfl⟩ := hc j hj.1 a ha (Outcome.scheduled h).symm
    exact T.asymm hw h
  obtain ⟨a, ha⟩ := source_on ht T ⟨u, hu⟩
  have hi : SourceOn T A i := only a ha ▸ ha
  have right (j : V) (hj : SourceOn T B j) : j = v := by
    by_contra hn
    suffices j = i from disjoint_left.mp hd hi.1 (this ▸ hj.1)
    refine hs.2 j ⟨mem_union_right _ hj.1, ?_⟩
    intro b hb h
    rcases mem_union.mp hb with hb | hb
    · exact hn (hc b hb j hj.1 (Outcome.scheduled h)).2
    exact hj.2 b hb h
  obtain ⟨b, hb⟩ := source_on ht T ⟨v, hv⟩
  have hv' : SourceOn T B v := right b hb ▸ hb
  simp [bank, hi.1, P.forced ⟨hi, only⟩, Q.forced ⟨hv', right⟩]

/-- Only throws inside the subtree can change its payments. -/
def LocalRule.Monotone (P : LocalRule G A) : Prop :=
  ∀ ⦃T U i j⦄, Flip T U i j → i ∈ A → j ∈ A → P.p U i ≤ P.p T i

private theorem bank_mono (P : LocalRule G A) (Q : LocalRule G B) (x : V)
    (hv : v ∈ B) (hd : Disjoint A B)
    (hc : ∀ i ∈ A, ∀ j ∈ B, G.Adj i j → i = u ∧ j = v)
    (hp : P.Monotone) (hf : Flip T U i j) (hj : j ∈ A ∪ B) (hw : U.beats u v) :
    bank P Q x v U i ≤ bank P Q x v T i := by
  by_cases hi : i ∈ A
  · rcases mem_union.mp hj with hj | hj
    · have hq := Q.stable.fixed hf (.inl (disjoint_left.mp hd hi))
      simp only [bank, hi, ↓reduceIte, hq]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (hp hf hi hj)
        (Q.stable.nonneg U v hv)) _
    obtain ⟨rfl, rfl⟩ := hc _ hi _ hj (Outcome.scheduled hf.1)
    exact (U.asymm hw hf.2.1).elim
  simp [bank, hi]

theorem bridge_rule (ht : G.IsAcyclic) (hu : u ∈ A) (hv : v ∈ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) (hd : Disjoint A B) (he : G.Adj u v)
    (hc : ∀ i ∈ A, ∀ j ∈ B, G.Adj i j → i = u ∧ j = v)
    (P : LocalRule G A) (Q : LocalRule G B) :
    ∃ R : LocalRule G (A ∪ B), P.Monotone → Q.Monotone → R.Monotone := by
  obtain ⟨x, hx, nx⟩ := fallback u ha
  obtain ⟨y, hy, ny⟩ := fallback v hb
  have hc' : ∀ j ∈ B, ∀ i ∈ A, G.Adj j i → j = v ∧ i = u :=
    fun j hj i hi e ↦ (hc i hi j hj e.symm).symm
  let p := fun T : Outcome G ↦ if T.beats u v then bank P Q x v T else bank Q P y u T
  have other {T : Outcome G} (hn : ¬ T.beats u v) := (T.adj.mp he).resolve_left hn
  refine ⟨⟨p, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro T i _
    unfold p
    split
    · exact bank_nonneg P Q x hv _ _
    exact bank_nonneg Q P y hu _ _
  · intro T U i j hf hi hj
    unfold p
    split <;> rename_i hT <;> split <;> rename_i hU
    · exact bank_flip P Q x hd hc hf hi hj hT hU
    · obtain ⟨rfl, rfl⟩ := hf.2.2 _ _ hT (other hU)
      rw [bank_endpoint P Q hu hv hd nx, add_comm (bank Q P _ _ _ _),
        bank_endpoint Q P hv hu hd.symm ny,
        P.stable.fixed hf (.inr (disjoint_left.mp hd.symm hv)),
        Q.stable.fixed hf (.inl (disjoint_left.mp hd hu)), mul_comm]
    · obtain ⟨rfl, rfl⟩ := hf.2.2 _ _ (other hT) hU
      rw [bank_endpoint Q P hv hu hd.symm ny, add_comm (bank P Q _ _ _ _),
        bank_endpoint P Q hu hv hd nx,
        P.stable.fixed hf (.inl (disjoint_left.mp hd.symm hv)),
        Q.stable.fixed hf (.inr (disjoint_left.mp hd hu)), mul_comm]
    · rw [union_comm] at hi hj
      exact bank_flip Q P y hd.symm hc' hf hi hj (other hT) (other hU)
  · intro T U i j hf hn
    have hp := P.stable.fixed hf (hn.imp (mt (mem_union_left _)) (mt (mem_union_left _)))
    have hq := Q.stable.fixed hf (hn.imp (mt (mem_union_right _)) (mt (mem_union_right _)))
    have ne : u ≠ i ∨ v ≠ j := by
      by_contra! h
      exact hn.elim (fun h' ↦ h' (h.1 ▸ mem_union_left _ hu))
        (fun h' ↦ h' (h.2 ▸ mem_union_right _ hv))
    have eq : T.beats u v ↔ U.beats u v :=
      ⟨fun h ↦ hf.keep h ne, fun h ↦ (T.adj.mp he).resolve_right fun e ↦
        hn.elim (fun h' ↦ h' ((hf.2.2 _ _ e h).1 ▸ mem_union_right _ hv))
          (fun h' ↦ h' ((hf.2.2 _ _ e h).2 ▸ mem_union_left _ hu))⟩
    funext a
    simp only [p, eq]
    split <;> simp only [bank, hp, hq]
  · intro T
    unfold p
    split
    · exact bank_total P Q v T hx
    rw [union_comm]
    exact bank_total Q P u T hy
  · intro T i hs
    unfold p
    split
    · exact bank_forced P Q x ht hu hv hd hc ‹_› hs
    rw [union_comm] at hs
    exact bank_forced Q P y ht hv hu hd.symm hc' (other ‹_›) hs
  · intro hp hq T U i j hf hi hj
    change p U i ≤ p T i
    unfold p
    split <;> rename_i hU <;> split <;> rename_i hT
    · exact bank_mono P Q x hv hd hc hp hf hj hU
    · obtain ⟨rfl, rfl⟩ := hf.2.2 _ _ (other hT) hU
      rw [bank, ite_eq_right (disjoint_left.mp hd.symm hv)]
      exact bank_nonneg Q P y hu _ _
    · obtain ⟨rfl, rfl⟩ := hf.2.2 _ _ hT (other hU)
      rw [bank, ite_eq_right (disjoint_left.mp hd hu)]
      exact bank_nonneg P Q x hv _ _
    · rw [union_comm] at hj
      exact bank_mono Q P y hu hd.symm hc' hq hf hj (other hU)

/-- Glue two zero rules across a single edge. Each side needs at least
two vertices to provide a fallback winner away from the bridge. -/
theorem bridge (ht : G.IsAcyclic) (hu : u ∈ A) (hv : v ∈ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) (hd : Disjoint A B) (he : G.Adj u v)
    (hc : ∀ i ∈ A, ∀ j ∈ B, G.Adj i j → i = u ∧ j = v)
    (pa : ZeroOn G A) (pb : ZeroOn G B) : ZeroOn G (A ∪ B) := by
  obtain ⟨P⟩ := pa
  obtain ⟨Q⟩ := pb
  obtain ⟨R, _⟩ := bridge_rule ht hu hv ha hb hd he hc P Q
  exact ⟨R⟩

end ScheduleCollusion.Tree
end
