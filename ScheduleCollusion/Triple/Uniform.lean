module

public import ScheduleCollusion.Triple.Model
import Mathlib.Tactic.FieldSimp

/-!
# Uniform payments when there are at least three sources

Use units of 1/(3n − 11). In these units the permitted change is n − 3.
If r low players are outside and u are inside, the coalition receives
u shares out of r + u.
-/

@[expose] public section

noncomputable section
namespace ScheduleCollusion.Triple

/-- Total number of payment units. -/
def budget (n : ℕ) : ℝ := 3 * n - 11

/-- Number of units that a coalition may gain. -/
def limit (n : ℕ) : ℝ := (n : ℝ) - 3

/-- Total payment to u low insiders sharing with r low outsiders. -/
def fair (n r u : ℕ) : ℝ := budget n * u / ((r : ℝ) + u)

variable {n r u v : ℕ}

theorem budget_pos (hn : 5 ≤ n) : 0 < budget n := by
  have : (5 : ℝ) ≤ n := by exact_mod_cast hn
  unfold budget
  linarith

theorem limit_two (hn : 5 ≤ n) : 2 ≤ limit n := by
  have : (5 : ℝ) ≤ n := by exact_mod_cast hn
  unfold limit
  linarith

theorem fair_nonneg (hn : 5 ≤ n) : 0 ≤ fair n r u := by
  have := budget_pos hn
  unfold fair
  positivity

theorem fair_mono (hn : 5 ≤ n) (hu : u ≤ v) : fair n r u ≤ fair n r v := by
  by_cases hz : u = 0
  · rw [hz, show fair n r 0 = 0 by simp [fair]]
    exact fair_nonneg hn
  have hv : 0 < v := by omega
  have le : (u : ℝ) ≤ v := by exact_mod_cast hu
  rw [fair, fair, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left le
    (mul_nonneg (budget_pos hn).le (Nat.cast_nonneg (α := ℝ) r))
  linarith

theorem fair_one (hn : 5 ≤ n) (hu : 1 ≤ u) (hr : r + u < n) :
    1 ≤ fair n r u := by
  have h₁ : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have h₃ : (r : ℝ) + u + 1 ≤ n := by exact_mod_cast (show r + u + 1 ≤ n by omega)
  rw [fair, le_div_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) r])]
  have := mul_le_mul_of_nonneg_left h₂ (budget_pos hn).le
  unfold budget at *
  linarith

theorem fair_from_one (hn : 5 ≤ n) (hr : r + 2 = n - 1) :
    fair n r 2 ≤ limit n := by
  have h : (r : ℝ) + 2 + 1 = n := by exact_mod_cast (show r + 2 + 1 = n by omega)
  rw [fair, div_le_iff₀ (by positivity), Nat.cast_ofNat, budget, limit]
  rw [show (r : ℝ) + 2 = n - 1 by linarith]
  nlinarith [sq_nonneg ((n : ℝ) - 5)]

theorem fair_from_two (hn : 5 ≤ n) (hu : u ≤ 2) (hr : n ≤ r + u + 2) :
    fair n r u ≤ 2 * limit n ∧ fair n r u ≤ (u : ℝ) + limit n := by
  have h₁ : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (u : ℝ) ≤ 2 := by exact_mod_cast hu
  have h₃ : (n : ℝ) ≤ r + (u : ℝ) + 2 := by exact_mod_cast hr
  have h₄ : (n : ℝ) - 2 ≤ r + (u : ℝ) := by linarith
  have h₅ : 0 < (r : ℝ) + u := by linarith
  have h₆ := limit_two hn
  unfold fair
  rw [div_le_iff₀ h₅, div_le_iff₀ h₅]
  constructor
  · refine (mul_le_mul_of_nonneg_left h₂ (budget_pos hn).le).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 2 * limit n by linarith))
    unfold budget limit
    nlinarith [sq_nonneg ((n : ℝ) - 4)]
  · apply le_trans _ (mul_le_mul_of_nonneg_left h₄
      (show 0 ≤ (u : ℝ) + limit n by linarith [Nat.cast_nonneg (α := ℝ) u]))
    have := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2 * (n : ℝ) - 9 by linarith)
    unfold budget limit
    nlinarith [sq_nonneg ((n : ℝ) - 5)]

private theorem range_bound (hn : 5 ≤ n) (r : ℕ) :
    fair n r 3 ≤ fair n r 1 + limit n := by
  have h₁ : budget n / 3 ≤ limit n := by unfold budget limit; linarith
  apply le_trans _ (add_le_add_right h₁ _)
  have h₂ := mul_nonneg (budget_pos hn).le
    (show 0 ≤ (r : ℝ) ^ 2 - 2 * r + 3 by nlinarith [sq_nonneg ((r : ℝ) - 1)])
  simp only [fair, Nat.cast_ofNat, Nat.cast_one]
  field_simp
  linarith

/-- When all insiders were high, the outside low players carry at
least half the field and at most two insiders can become low. -/
private theorem empty_bound (hn : 5 ≤ n) (hr : n + 1 ≤ 2 * r) :
    fair n r 2 ≤ limit n := by
  have h₁ : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (n : ℝ) + 1 ≤ 2 * r := by exact_mod_cast hr
  rw [fair, div_le_iff₀ (by positivity), Nat.cast_ofNat, budget, limit]
  by_cases he : r ≤ 3
  · have : (r : ℝ) = 3 := by exact_mod_cast (show r = 3 by omega)
    rw [this]
    nlinarith
  have h₃ : (4 : ℝ) ≤ r := by exact_mod_cast (show 4 ≤ r by omega)
  nlinarith

/-- The change between two uniform low-player lotteries. -/
theorem fair_gain (hn : 5 ≤ n) (hv : v ≤ 3)
    (hz : u = 0 → n + 1 ≤ 2 * r ∧ v ≤ 2) :
    fair n r v ≤ fair n r u + limit n := by
  rcases Nat.eq_zero_or_pos u with hu | hu
  · obtain ⟨hr, le⟩ := hz hu
    exact (fair_mono hn le).trans ((empty_bound hn hr).trans
      (le_add_of_nonneg_left (fair_nonneg hn)))
  exact (fair_mono hn hv).trans ((range_bound hn r).trans
    (add_le_add_left (fair_mono hn hu) _))

end ScheduleCollusion.Triple
end
