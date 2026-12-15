module

public import ScheduleCollusion.Example.Model

/-!
# Lower bounds for the two-by-three schedule

Use the outcome in which all leaves win and its six neighbours.
All comparisons are labelled. Summing over the two choices of hub
and three choices of omitted leaf avoids any symmetry assumption.
-/

@[expose] public section

namespace ScheduleCollusion.K23

open Finset

/-- Hub h beats a and every other match goes to a leaf. -/
def oneWin (h : Fin 2) (a : Fin 3) : Fin 64 := 63 - 2 ^ (3 * h.val + a.val)

/-- Two distinct leaves have lost once each. -/
def twoWins (h k : Fin 2) (a b : Fin 3) : Fin 64 := oneWin h a - 2 ^ (3 * k.val + b.val)

private theorem first : ∀ h a, Flip (play 63) (play (oneWin h a)) (leaf a) (hub h) := by
  decide +kernel

private theorem second : ∀ h k a b, a ≠ b →
    Flip (play (oneWin h a)) (play (twoWins h k a b)) (leaf b) (hub k) := by
  decide +kernel

private theorem last : ∀ h k a b c, a ≠ b → a ≠ c → b ≠ c →
    UniqueSource (play (twoWins h k a b)) (leaf c) := by
  decide +kernel

variable {r : Rule K23} {g : ℝ}

private theorem sum_five (r : Rule K23) (u : Fin 64) :
    r.p (play u) (hub 0) + r.p (play u) (hub 1) + r.p (play u) (leaf 0) +
      r.p (play u) (leaf 1) + r.p (play u) (leaf 2) = 1 := by
  have h := r.sum_one (play u)
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three] at h
  simp only [hub, leaf]
  linarith

private theorem give_away (hc : SourceConsistent r) (hg : Gain r 3 g)
    {T U : Outcome K23} {x y z w : Player} (hu : UniqueSource U w)
    (hi : Internal T U {x, y, z}) (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z)
    (h₄ : x ≠ w) (h₅ : y ≠ w) (h₆ : z ≠ w) :
    r.p T x + r.p T y + r.p T z ≤ g := by
  have le := hg U T _ card_le_three hi.symm
  rw [sum_insert (by simp [h₁, h₂]), sum_pair h₃, sum_insert (by simp [h₁, h₂]),
    sum_pair h₃, hc.zero hu h₄, hc.zero hu h₅, hc.zero hu h₆] at le
  linarith

private theorem hub_bound (hc : SourceConsistent r) (hg : Gain r 3 g) (h : Fin 2) :
    3 * r.p (play 63) (hub h) + 2 * (r.p (play 63) (leaf 0) +
      r.p (play 63) (leaf 1) + r.p (play 63) (leaf 2)) ≤ 3 * g := by
  have each (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      r.p (play 63) (hub h) + r.p (play 63) (leaf a) + r.p (play 63) (leaf b) ≤ g := by
    apply give_away hc hg (last h h a b c hab hac hbc)
    · exact ((first h a).internal (by simp) (by simp)).trans
        ((second h h a b hab).internal (by simp) (by simp))
    all_goals simp [hub, leaf, hab, hac, hbc]
  linarith [each 0 1 2 (by decide) (by decide) (by decide),
    each 0 2 1 (by decide) (by decide) (by decide),
    each 1 2 0 (by decide) (by decide) (by decide)]

private theorem neighbor (hc : SourceConsistent r) (hg : Gain r 3 g)
    (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    r.p (play 63) (hub 0) + r.p (play 63) (hub 1) + r.p (play 63) (leaf a) ≤ 7 * g - 3 := by
  let U := play (oneWin 0 a)
  have both (i j : Fin 3) (hai : a ≠ i) (haj : a ≠ j) (hij : i ≠ j) :
      r.p U (hub 0) + r.p U (hub 1) + r.p U (leaf i) ≤ g := by
    apply give_away hc hg (last 0 0 a i j hai haj hij)
    · exact (second 0 0 a i hai).internal (by simp) (by simp)
    all_goals simp [hub, leaf, hij]
  have single (h : Fin 2) (i j : Fin 3) (hai : a ≠ i) (haj : a ≠ j) (hij : i ≠ j) :
      r.p U (hub h) + r.p U (leaf a) + r.p U (leaf i) ≤ g := by
    apply give_away hc hg (last 0 h a i j hai haj hij)
    · exact (second 0 h a i hai).internal (by simp) (by simp)
    all_goals simp [hub, leaf, hai, haj, hij]
  have hs : ({a, b, c} : Finset (Fin 3)) = univ :=
    eq_univ_of_card _ (by rw [card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩, Fintype.card_fin])
  have tot := r.sum_one U
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, ← hs, sum_insert (by simp [hab, hac]),
    sum_pair hbc] at tot
  have back := hg U (play 63) {hub 0, hub 1, leaf a} card_le_three
    ((first 0 a).symm.internal (by simp) (by simp))
  simp only [hub, leaf, sum_insert, mem_insert, mem_singleton, Sum.inl.injEq,
    Sum.inl_ne_inr, not_false_eq_true, Fin.zero_ne_one, or_false, sum_singleton] at back
  change r.p U (hub 0) + r.p U (hub 1) +
    (r.p U (leaf a) + (r.p U (leaf b) + r.p U (leaf c))) = 1 at tot
  linarith [both b c hab hac hbc, both c b hac hab hbc.symm,
    single 0 b c hab hac hbc, single 0 c b hac hab hbc.symm,
    single 1 b c hab hac hbc, single 1 c b hac hab hbc.symm]

/-- The two classes of triple comparisons force eleven times the gain to be at least six. -/
theorem lower (hc : SourceConsistent r) (hg : Gain r 3 g) : 6 / 11 ≤ g := by
  linarith [sum_five r 63, hub_bound hc hg 0, hub_bound hc hg 1,
    neighbor hc hg 0 1 2 (by decide) (by decide) (by decide),
    neighbor hc hg 1 0 2 (by decide) (by decide) (by decide),
    neighbor hc hg 2 0 1 (by decide) (by decide) (by decide)]

/-- Monotonicity forces zero hub mass when all leaves win. -/
theorem lower_monotone (hc : SourceConsistent r) (hm : MonotoneRule r) (hg : Gain r 3 g) :
    2 / 3 ≤ g := by
  have zero (h : Fin 2) : r.p (play 63) (hub h) ≤ 0 := by
    have last' := last h h 0 1 2 (by decide) (by decide) (by decide)
    have eq := hc.zero last' (show hub h ≠ leaf 2 by simp [hub, leaf])
    exact (hm _ _ _ _ (first h 0).symm).trans
      ((hm _ _ _ _ (second h h 0 1 (by decide)).symm).trans_eq eq)
  linarith [sum_five r 63, zero 0, zero 1, hub_bound hc hg 0, hub_bound hc hg 1]

end ScheduleCollusion.K23
