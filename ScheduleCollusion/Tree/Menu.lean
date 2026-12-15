module

public import ScheduleCollusion.Tree.Drawing

/-!
# Enumerating branch multisets of bounded total size

Each branch type contributes a multiplicity. The enumeration is complete
up to sibling permutation, which preserves rooted views. The large-order
case uses the same multiplicity decomposition without enumeration.
-/

@[expose] public section

namespace ScheduleCollusion.Tree

open Shape Twig

variable {xs ys : List Shape} {a : Shape}

/-- Total order of a forest of branches. -/
def weight (xs : List Shape) := (xs.map Shape.size).sum

theorem rose_size (xs : List Shape) : (rose xs).size = 1 + weight xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [rose, size, ih]
    simp only [weight, List.map_cons, List.sum_cons] at *
    omega

theorem weight_perm (p : xs.Perm ys) : weight xs = weight ys := by
  exact (p.map Shape.size).sum_eq

theorem weight_block (k : ℕ) (a : Shape) (ys : List Shape) :
    weight (List.replicate k a ++ ys) = k * a.size + weight ys := by
  simp [weight, List.sum_replicate]

theorem peel (h : ∀ b ∈ xs, b ∈ a :: ys) :
    ∃ k zs, xs.Perm (List.replicate k a ++ zs) ∧ ∀ b ∈ zs, b ∈ ys := by
  induction xs with
  | nil => exact ⟨0, [], .refl _, by simp⟩
  | cons b xs ih =>
    obtain ⟨k, zs, p, hz⟩ := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    rcases List.mem_cons.mp (h b (by simp)) with rfl | hb
    · exact ⟨k + 1, zs, p.cons _, hz⟩
    refine ⟨k, b :: zs, (p.cons b).trans List.perm_middle.symm, ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hb
    exact hz _ hc

/-- All lists in the order of the supplied catalogue, of total size n. -/
def menus : List Shape → ℕ → List (List Shape)
  | [], n => if n = 0 then [[]] else []
  | a :: as, n => (List.range (n / a.size + 1)).flatMap fun k ↦
    (menus as (n - k * a.size)).map (List.replicate k a ++ ·)

theorem menus_complete (h : ∀ b ∈ xs, b ∈ ys) :
    ∃ zs ∈ menus ys (weight xs), xs.Perm zs := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨[], by simp [menus, weight], .refl _⟩
    | cons a xs => exact (List.not_mem_nil (h a (by simp))).elim
  | cons a ys ih =>
    obtain ⟨k, zs, p, hz⟩ := peel h
    obtain ⟨ws, hw, q⟩ := ih hz
    have he := (weight_perm p).trans (weight_block k a zs)
    refine ⟨_, ?_, p.trans (q.append_left _)⟩
    rw [menus, List.mem_flatMap]
    refine ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_div_iff_mul_le a.positive).mpr (by omega))), ?_⟩
    rw [show weight xs - k * a.size = weight zs by omega]
    exact List.mem_map.mpr ⟨ws, hw, rfl⟩

/-- Branch types surviving the small edge cuts, in enumeration order. -/
def catalogue (n : ℕ) : List Shape :=
  if n ≤ 3 then [L]
  else if n ≤ 5 then [L, E]
  else if n = 7 then [L, E, C, D]
  else if n = 9 then [L, C, T, U]
  else if n = 10 then [L, C, Q, F]
  else [L, C]

end ScheduleCollusion.Tree
