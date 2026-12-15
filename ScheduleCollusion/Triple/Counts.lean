module

public import ScheduleCollusion.Triple.Uniform

/-!
# The coalition gain calculation

A tally records k players, t losses, i sources and u low players. Counts
outside the coalition are fixed. The three possible payment regimes
depend on whether the global source count is one, two or larger.
-/

@[expose] public section

noncomputable section
namespace ScheduleCollusion.Triple

/-- Every non-source loses at least once and every high player at least twice.
When everyone is low this accounts for all losses. -/
structure Tally (k t i u : ℕ) : Prop where
  sources : i ≤ u
  low : u ≤ k
  losses : 2 * k ≤ t + i + u
  exact_low : u = k → t + i = k

/-- Payment in units to i sources and u low players, with s sources and l
low players in the whole field. -/
def units (n s l i u : ℕ) : ℝ :=
  if s = 1 then budget n * i
  else if s = 2 then ((n : ℝ) - 5) * i + u
  else budget n * u / (l : ℝ)

variable {n k t i j o r u v : ℕ}

private def Close (n : ℕ) (p q : ℝ) := p ≤ q + limit n ∧ q ≤ p + limit n

private theorem from_one (hn : 5 ≤ n) (hk : k ≤ 3) (_ht : 0 < t) (hr : r + k ≤ n)
    (a : Tally k t i u) (b : Tally k t j v)
    (a' : Tally n (n - 1) (o + i) (r + u)) (b' : Tally n (n - 1) (o + j) (r + v))
    (hs : o + i = 1) (hj : i ≤ j) :
    Close n (units n (o + i) (r + u) i u) (units n (o + j) (r + v) j v) := by
  obtain ⟨ai, au, al, ae⟩ := a
  obtain ⟨bj, bv, bl, be⟩ := b
  obtain ⟨ao, ar, atot, ax⟩ := a'
  obtain ⟨bo, br, btot, bx⟩ := b'
  have h₅ : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have h₂ := limit_two hn
  rw [Close, units, units, hs]
  by_cases h : o + j = 1
  · have eq : j = i := by omega
    rw [h, eq]
    simp [show 0 ≤ limit n by linarith]
  by_cases h' : o + j = 2
  · rw [h']
    rcases (show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 2 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hv : (v : ℝ) ≤ 2 := by exact_mod_cast (show v ≤ 2 by omega)
      norm_num [budget, limit]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) v]
    · have hv : (2 : ℝ) ≤ v := by exact_mod_cast (show 2 ≤ v by omega)
      have hv' : (v : ℝ) ≤ 3 := by exact_mod_cast (show v ≤ 3 by omega)
      norm_num [budget, limit]
      constructor <;> linarith
  have hi : i = 0 := by omega
  have hv : v = 2 := by omega
  have eq : r + 2 = n - 1 := by omega
  simp only [ite_eq_right h, ite_eq_right h', ite_true, hi, hv, Nat.cast_zero, mul_zero,
    Nat.cast_add, zero_add]
  exact ⟨add_nonneg (fair_nonneg (r := r) (u := 2) hn) (by linarith), fair_from_one hn eq⟩

private theorem from_two (hn : 5 ≤ n) (hk : k ≤ 3) (_ht : 0 < t) (hr : r + k ≤ n)
    (a : Tally k t i u) (b : Tally k t j v)
    (a' : Tally n (n - 1) (o + i) (r + u)) (b' : Tally n (n - 1) (o + j) (r + v))
    (hs : o + i = 2) (hj : i ≤ j) :
    Close n (units n (o + i) (r + u) i u) (units n (o + j) (r + v) j v) := by
  obtain ⟨ai, au, al, ae⟩ := a
  obtain ⟨bj, bv, bl, be⟩ := b
  obtain ⟨ao, ar, atot, ax⟩ := a'
  obtain ⟨bo, br, btot, bx⟩ := b'
  have h₅ : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have h₂ := limit_two hn
  rw [Close, units, units, hs]
  by_cases h : o + j = 2
  · have eq : j = i := by omega
    have same : v = u := by omega
    rw [h, eq, same]
    simp [show 0 ≤ limit n by linarith]
  have hv : v ≤ 2 := by omega
  have hl := fair_one (r := r) (u := v) hn (by omega) (by omega)
  have ⟨hm, ha⟩ := fair_from_two (r := r) hn hv (by omega)
  have e : o + j ≠ 1 := by omega
  simp only [ite_eq_right h, ite_eq_right e, ite_true, Nat.cast_add,
    show (2 : ℕ) ≠ 1 by decide, ite_false]
  unfold fair at hl hm ha
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · have h₁ : (v : ℝ) ≤ u := by exact_mod_cast (show v ≤ u by omega)
    have h₃ : (u : ℝ) ≤ 3 := by exact_mod_cast (show u ≤ 3 by omega)
    rw [Nat.cast_zero, mul_zero, zero_add]
    constructor <;> linarith
  · have h₁ : (2 : ℝ) ≤ u := by exact_mod_cast (show 2 ≤ u by omega)
    have h₃ : (u : ℝ) ≤ 3 := by exact_mod_cast (show u ≤ 3 by omega)
    rw [Nat.cast_one, mul_one]
    unfold limit at *
    constructor <;> linarith

private theorem many (hn : 5 ≤ n) (hk : k ≤ 3)
    (a : Tally k t i u) (b : Tally k t j v)
    (a' : Tally n (n - 1) (o + i) (r + u)) (hs : 3 ≤ o + i) (hj : 3 ≤ o + j) :
    units n (o + j) (r + v) j v ≤ units n (o + i) (r + u) i u + limit n := by
  have h₁ : o + i ≠ 1 := by omega
  have h₂ : o + i ≠ 2 := by omega
  have h₃ : o + j ≠ 1 := by omega
  have h₄ : o + j ≠ 2 := by omega
  simp only [units, h₁, h₂, h₃, h₄, ite_false, Nat.cast_add]
  apply fair_gain hn (b.low.trans hk)
  intro he
  obtain ⟨_, _, al, _⟩ := a
  obtain ⟨bj, bv, _, be⟩ := b
  obtain ⟨ao, _, atot, _⟩ := a'
  omega

/-- Any effective coalition of at most three, with unchanged outside records
and unchanged total losses, gains at most n − 3 units. -/
theorem units_gain (hn : 5 ≤ n) (hk : k ≤ 3) (ht : 0 < t) (hr : r + k ≤ n)
    (a : Tally k t i u) (b : Tally k t j v)
    (a' : Tally n (n - 1) (o + i) (r + u)) (b' : Tally n (n - 1) (o + j) (r + v)) :
    units n (o + j) (r + v) j v ≤ units n (o + i) (r + u) i u + limit n := by
  have ha : 1 ≤ o + i := by have := a'.low; have := a'.losses; omega
  have hb : 1 ≤ o + j := by have := b'.low; have := b'.losses; omega
  rcases le_total i j with h | h
  · by_cases h₁ : o + i = 1
    · exact (from_one hn hk ht hr a b a' b' h₁ h).2
    by_cases h₂ : o + i = 2
    · exact (from_two hn hk ht hr a b a' b' h₂ h).2
    exact many hn hk a b a' (by omega) (by omega)
  · by_cases h₁ : o + j = 1
    · exact (from_one hn hk ht hr b a b' a' h₁ h).1
    by_cases h₂ : o + j = 2
    · exact (from_two hn hk ht hr b a b' a' h₂ h).1
    exact many hn hk a b a' (by omega) (by omega)

end ScheduleCollusion.Triple
end
