module

public import ScheduleCollusion.Example.Tables

/-!
# The two-by-three gap

A changed edge gives two active players. Thus a coalition of at most
three is the active set or the active set with one additional player.
The checked integer tables cover both possibilities.
-/

@[expose] public section

namespace ScheduleCollusion

open Finset

namespace K23

variable {u v : Fin 64} {S : Finset Player} {i j : Player}
  {t : List ℕ} {a d : ℕ} {m : Bool}

private theorem endpoints (e : (play u).beats i j) (f : (play v).beats j i) :
    i ∈ ends u v ∧ j ∈ ends u v := by
  have a : result u i j = true := e
  have b : result v j i = true := f
  exact ⟨mem_filter.mpr ⟨mem_univ _, j, fun he ↦
      (play v).asymm f (he.symm.trans a)⟩,
    mem_filter.mpr ⟨mem_univ _, i, fun he ↦ (play u).asymm e (he.trans b)⟩⟩

private theorem contained (h : Internal (play u) (play v) S) : ends u v ⊆ S := by
  intro x hx
  obtain ⟨_, y, ne⟩ := mem_filter.mp hx
  by_cases ha : result u x y = true
  · have e : (play u).beats x y := ha
    have f := ((play v).adj.mp (Outcome.scheduled e)).resolve_left
      (fun f ↦ ne (ha.trans (Eq.symm f)))
    exact (h _ _ e f).1
  have hb : result v x y = true := by
    cases e : result u x y <;> cases f : result v x y <;> simp_all
  have e : (play v).beats x y := hb
  have f := ((play u).adj.mp (Outcome.scheduled e)).resolve_left ha
  exact (h _ _ f e).2

private theorem safe (hu : Valid t d a m u) (hk : S.card ≤ 3)
    (h : Internal (play u) (play v) S) (hne : play u ≠ play v) :
    Safe t a u v S := by
  obtain ⟨x, y, e, f⟩ := exists_reversal hne
  obtain ⟨hx, hy⟩ := endpoints e f
  have lo : 2 ≤ (ends u v).card :=
    one_lt_card.mpr ⟨x, hx, y, hy, (Outcome.scheduled e).ne⟩
  have sub := contained h
  have hi := (card_le_card sub).trans hk
  obtain ⟨base, extra⟩ := hu.2.2 v lo hi
  rcases (card_le_card sub).eq_or_lt with eq | lt
  · rwa [← eq_of_subset_of_card_le sub eq.ge]
  have two : (ends u v).card = 2 := by omega
  obtain ⟨z, hz⟩ := card_eq_one.mp
    (show (S \ ends u v).card = 1 by rw [card_sdiff_of_subset sub]; omega)
  have eq := sdiff_union_of_subset sub
  rw [hz, singleton_union] at eq
  exact eq ▸ (extra two).1 z

private theorem throw (hu : Valid t d a true u) (hf : Flip (play u) (play v) i j) :
    pay t v i ≤ pay t u i := by
  obtain ⟨hi, hj⟩ := endpoints hf.1 hf.2.1
  have lo : 2 ≤ (ends u v).card :=
    one_lt_card.mpr ⟨i, hi, j, hj, (Outcome.scheduled hf.1).ne⟩
  have sub : ends u v ⊆ {i, j} := contained (hf.internal (by simp) (by simp))
  have le := (card_le_card sub).trans card_le_two
  exact ((hu.2.2 v lo (by omega)).2 (le_antisymm le lo)).2 rfl i hi j hj hf

/-- Interpret a checked integer table on arbitrary outcomes. -/
theorem sound (hd : 0 < d) (h : ∀ u, Valid t d a m u) :
    ∃ r : Rule K23, SourceConsistent r ∧ Gain r 3 ((a : ℝ) / d) ∧
      (m = true → MonotoneRule r) := by
  choose code hc using represented
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  let r : Rule K23 := {
    p := fun T i ↦ (pay t (code T) i : ℝ) / d
    nonneg := fun _ _ ↦ by positivity
    sum_one := fun T ↦ by
      rw [← sum_div, ← Nat.cast_sum, (h (code T)).1, div_self hp.ne'] }
  refine ⟨r, ?_, ?_, ?_⟩
  · intro T i hu
    have he := (h (code T)).2.1 i (by rw [hc]; exact hu)
    simp only [r, he, div_self hp.ne']
  · intro T U S hk hi
    by_cases eq : T = U
    · subst U
      exact le_add_of_nonneg_right (by positivity)
    have le := safe (v := code U) (h (code T)) hk (by rwa [hc, hc]) (by rwa [hc, hc])
    simp only [r, ← sum_div, ← add_div, ← Nat.cast_sum, ← Nat.cast_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr le) hp.le
  · rintro rfl T U i j hf
    have le := throw (v := code U) (i := i) (j := j) (h (code T)) (by rwa [hc, hc])
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr le) hp.le

end K23

/-- The unrestricted triple price exceeds the ledger prediction of one half. -/
theorem alpha_K23 : IsLeast (bounds K23 3) (6 / 11) := by
  obtain ⟨r, hc, hg, _⟩ := K23.sound (by decide : 0 < 22) (fun u ↦ (K23.checked u).2)
  refine ⟨⟨r, hc, ?_⟩, ?_⟩
  · convert hg using 1
    norm_num
  · rintro _ ⟨_, h, g⟩
    exact K23.lower h g

/-- The monotone triple price is strictly higher still. -/
theorem alpha_K23_monotone : IsLeast (monotoneBounds K23 3) (2 / 3) := by
  obtain ⟨r, hc, hg, hm⟩ := K23.sound (by decide : 0 < 6) (fun u ↦ (K23.checked u).1)
  refine ⟨⟨r, hc, hm rfl, ?_⟩, ?_⟩
  · convert hg using 1
    norm_num
  · rintro _ ⟨_, h, m, g⟩
    exact K23.lower_monotone h m g

end ScheduleCollusion
