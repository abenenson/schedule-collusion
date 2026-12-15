module

public import ScheduleCollusion.Tree.Exceptions

/-!
# Monotone prices on the exceptional five-vertex trees

On the fork, add two throw inequalities to eight pair inequalities.
They contribute no gain allowance, raising the lower bound to one eighth.
-/

@[expose] public section

namespace ScheduleCollusion.Tree

open Table

/-- Monotone upper witness on the five-vertex path. -/
def pathRows : Table :=
  { path5 with width := 4, rows := [[0x6, 0x60, 0x600, 0x4110, 0x10401, 0x6000, 0x600, 0x6000,
    0x6, 0x10014, 0x600, 0x30300, 0x10500, 0x60000, 0x600, 0x60000]] }

/-- Monotone upper witness on the five-vertex fork. -/
def forkRows : Table :=
  { fork with
    den := 8
    gain := 1
    width := 4
    rows := [[0x8, 0x80, 0x800, 0x70010, 0x8000, 0x10610, 0x51110, 0x710,
      0x2501, 0x80000, 0x10700, 0x80000, 0x14300, 0x30500, 0x50300, 0x1610]] }

private theorem upper (t : Table) (ht : t.check = true) (hm : Throws (check_header ht)) :
    (t.gain : ℝ) / t.den ∈ monotoneBounds t.graph 2 := by
  obtain ⟨r, hc, hg, _, hs⟩ := t.sound_with_throws ht
  exact ⟨r, hc, hs hm, (pairGain_iff _ _).mp hg⟩

private theorem fork_floor {r : Rule fork.graph} {g : ℝ}
    (hc : SourceConsistent r) (hm : MonotoneRule r) (hg : Gain r 2 g) : 1 / 8 ≤ g := by
  have h := check_header fork_checked
  let p : Fin 16 → Fin 5 → ℝ := fun u ↦ r.p (play h u)
  have gain := (pairGain_iff _ _).mpr hg
  have d0 : p 6 0 + p 6 3 ≤ p 2 0 + p 2 3 + g :=
    gain.2 _ _ _ _ (flip_match h (2 : Fin 16) (2 : Fin 4))
  have d1 : p 10 1 + p 10 4 ≤ p 2 1 + p 2 4 + g :=
    gain.2 _ _ _ _ (flip_match h (2 : Fin 16) (3 : Fin 4))
  have d2 : p 6 0 + p 6 2 ≤ p 4 0 + p 4 2 + g :=
    gain.2 _ _ _ _ (flip_match h (4 : Fin 16) (1 : Fin 4))
  have d3 : p 12 1 + p 12 4 ≤ p 4 1 + p 4 4 + g :=
    gain.2 _ _ _ _ (flip_match h (4 : Fin 16) (3 : Fin 4))
  have d4 : p 10 0 + p 10 2 ≤ p 8 0 + p 8 2 + g :=
    gain.2 _ _ _ _ (flip_match h (8 : Fin 16) (1 : Fin 4))
  have d5 : p 12 0 + p 12 3 ≤ p 8 0 + p 8 3 + g :=
    gain.2 _ _ _ _ (flip_match h (8 : Fin 16) (2 : Fin 4))
  have d6 : p 8 1 + p 8 0 ≤ p 9 1 + p 9 0 + g :=
    gain.2 _ _ _ _ (flip_match h (9 : Fin 16) (0 : Fin 4))
  have d7 : p 6 4 + p 6 1 ≤ p 14 4 + p 14 1 + g :=
    gain.2 _ _ _ _ (flip_match h (14 : Fin 16) (3 : Fin 4))
  have m8 : p 12 2 ≤ p 14 2 := hm _ _ _ _ (flip_match h (14 : Fin 16) (1 : Fin 4))
  have m9 : p 10 3 ≤ p 14 3 := hm _ _ _ _ (flip_match h (14 : Fin 16) (2 : Fin 4))
  have total (u : Fin 16) : p u 0 + p u 1 + p u 2 + p u 3 + p u 4 = 1 := by
    have ht : ∑ i, p u i = 1 := r.sum_one _
    simpa [Fin.sum_univ_succ, add_assoc] using ht
  have pos (u : Fin 16) (i : Fin 5) : 0 ≤ p u i := r.nonneg _ _
  have a : p 2 2 = 1 :=
    hc _ _ ((source_singleton h (2 : Fin 16) (2 : Fin 5)).mpr (by decide +kernel))
  have b : p 4 3 = 1 :=
    hc _ _ ((source_singleton h (4 : Fin 16) (3 : Fin 5)).mpr (by decide +kernel))
  have c : p 9 4 = 1 :=
    hc _ _ ((source_singleton h (9 : Fin 16) (4 : Fin 5)).mpr (by decide +kernel))
  linarith only [d0, d1, d2, d3, d4, d5, d6, d7, m8, m9, a, b, c,
    total 2, total 4, total 6, total 8, total 9, total 10, total 12, total 14,
    pos 6 0, pos 8 1, pos 8 4, pos 9 2, pos 9 3, pos 14 0]

/-- On the five-vertex path the unrestricted optimum survives monotonicity. -/
theorem alpha_path5_monotone : IsLeast (monotoneBounds path5.graph 2) (1 / 6) := by
  refine ⟨?_, ?_⟩
  · have h := upper pathRows (by decide +kernel) (by decide +kernel)
    change (1 : ℝ) / 6 ∈ monotoneBounds pathRows.graph 2
    simpa [pathRows, path5] using h
  · rintro _ ⟨r, hc, _, hg⟩
    exact alpha_path5.2 ⟨r, hc, hg⟩

/-- On the fork monotonicity raises the price from 1/13 to 1/8. -/
theorem alpha_fork_monotone : IsLeast (monotoneBounds fork.graph 2) (1 / 8) := by
  refine ⟨?_, ?_⟩
  · have h := upper forkRows (by decide +kernel) (by decide +kernel)
    change (1 : ℝ) / 8 ∈ monotoneBounds forkRows.graph 2
    simpa [forkRows] using h
  · rintro _ ⟨_, hc, hm, hg⟩
    exact fork_floor hc hm hg

end ScheduleCollusion.Tree
