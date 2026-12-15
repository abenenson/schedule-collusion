module

public import ScheduleCollusion.Triple.Path
public import ScheduleCollusion.Sources

/-!
# Lower bound for triples

Two leaves of a length-two path beat its middle player. The path can
crown the middle player, and either endpoint can hand victory to the
opposite endpoint. Count each uninvolved player in turn as a member
of the coalition reversing one match.
-/

@[expose] public section

namespace ScheduleCollusion

open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {T U P : Outcome G} {S : Finset V}
  {a b d : V}

/-- Internal changes compose on the same coalition. -/
theorem Internal.trans (h : Internal T U S) (h' : Internal U P S) : Internal T P S := by
  intro i j e f
  rcases U.adj.mp (Outcome.scheduled e) with k | k
  · exact h' _ _ k f
  · exact h _ _ e k

/-- A reversal is internal to every coalition containing both endpoints. -/
theorem Flip.internal (h : Flip T U a b) (ha : a ∈ S) (hb : b ∈ S) : Internal T U S := by
  intro i j e f
  obtain ⟨rfl, rfl⟩ := h.2.2 _ _ e f
  exact ⟨ha, hb⟩

variable [Fintype V] {r : Rule G}

/-- Source consistency gives zero to every player other than the unique source. -/
theorem SourceConsistent.zero (hc : SourceConsistent r) (hu : UniqueSource T a)
    (hn : b ≠ a) : r.p T b = 0 := by
  have le := r.pair_le_one T hn
  rw [hc T a hu] at le
  exact le_antisymm (by linarith) (r.nonneg T b)

namespace Triple

omit [Fintype V] in
private theorem promoted (hm : Mark T b a) (hf : Flip T U b a) : IsSource U a := by
  intro j e
  have ne := (Outcome.scheduled hf.1).ne'
  have eq := hm.2 j (hf.symm.keep e (.inr ne))
  exact U.asymm hf.2.1 (eq ▸ e)

/-- A two-source outcome obtained by reversing the two arms of a path. -/
theorem obstruction (h : SoleTree G) :
    ∃ (P : Outcome G) (a b d : V), a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
      (∃ T, UniqueSource T b ∧ Internal P T {a, b, d}) ∧
      (∃ U, UniqueSource U a ∧ Flip P U d b) ∧
      (∃ W, UniqueSource W d ∧ Flip P W a b) := by
  obtain ⟨T, b, a, d, ht, ma, md, ne⟩ := two_marks h
  have ba := (Outcome.scheduled ma.1).ne
  have bd := (Outcome.scheduled md.1).ne
  obtain ⟨U, fu⟩ := exists_flip ma.1
  have hu := fu.symm.swap (fun h ↦ h _ (promoted ma fu)) ht
  have mu : Mark U b d := ⟨fu.keep md.1 (.inr ne.symm),
    fun j e ↦ md.2 _ (fu.symm.keep e (.inr bd.symm))⟩
  obtain ⟨P, fp⟩ := exists_flip mu.1
  have hp := promoted mu fp
  obtain ⟨W, fw⟩ := exists_flip (fp.keep fu.2.1 (.inl ba.symm))
  refine ⟨P, a, b, d, ba.symm, ne, bd, ⟨T, ht, ?_⟩, ⟨U, hu, fp.symm⟩, ⟨W, ?_, fw⟩⟩
  · exact ((fu.internal (by simp) (by simp)).trans (fp.internal (by simp) (by simp))).symm
  refine ⟨fw.symm.source hp ne.symm, ?_⟩
  intro i hi
  by_contra hid
  have hib : i ≠ b := fun e ↦ hi d (e.symm ▸ fw.keep fp.2.1 (.inl ne.symm))
  have hia := hu.2 i (fp.source (fw.source hi hib) hid)
  exact hi b (hia.symm ▸ fw.2.1)

variable {g : ℝ}

private theorem concede (hc : SourceConsistent r) (hg : Gain r 3 g)
    (hu : UniqueSource U d) (hf : Flip P U a b) (ha : a ≠ d) (hb : b ≠ d)
    {j : V} (h₁ : a ≠ j) (h₂ : b ≠ j) (h₃ : j ≠ d) :
    r.p P a + r.p P b + r.p P j ≤ g := by
  have ne := (Outcome.scheduled hf.1).ne
  have h := hg U P {a, b, j} card_le_three (hf.symm.internal (by simp) (by simp))
  rw [sum_insert (by simp [ne, h₁]), sum_pair h₂, sum_insert (by simp [ne, h₁]),
    sum_pair h₂, hc.zero hu ha, hc.zero hu hb, hc.zero hu h₃] at h
  linarith

private theorem average (hn : 5 ≤ Fintype.card V) (ha : a ≠ b) (hd : a ≠ d) (hb : b ≠ d)
    (h : 1 ≤ r.p P a + r.p P b + r.p P d + g)
    (hj : ∀ j ∉ ({a, b, d} : Finset V),
      r.p P a + r.p P b + r.p P d + 2 * r.p P j ≤ 2 * g) :
    triplePrice (Fintype.card V) ≤ g := by
  let S : Finset V := {a, b, d}
  have cs : S.card = 3 := card_triple_eq_three_iff.mpr ⟨ha, hd, hb⟩
  have eq := sum_add_sum_compl S (r.p P)
  rw [r.sum_one, show ∑ i ∈ S, r.p P i = r.p P a + (r.p P b + r.p P d) by
    rw [show S = {a, b, d} from rfl, sum_insert (by simp [ha, hd]), sum_pair hb]] at eq
  have le := sum_le_sum (s := Sᶜ) fun j hj' ↦ hj j (mem_compl.mp hj')
  rw [sum_add_distrib, ← mul_sum, sum_const, sum_const, card_compl, cs, nsmul_eq_mul,
    nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_ofNat] at le
  have n : (5 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  rw [triplePrice, div_le_iff₀ (by linarith)]
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr n)]

/-- The obstruction uses only three vertices in the tree, but all players
in the field contribute to the averaging bound. -/
theorem lower (h : SoleTree G) (hn : 5 ≤ Fintype.card V)
    (hc : SourceConsistent r) (hg : Gain r 3 g) :
    triplePrice (Fintype.card V) ≤ g := by
  obtain ⟨P, a, b, d, ha, hd, hb, ⟨T, ht, it⟩, ⟨U, hu, fu⟩, ⟨W, hw, fw⟩⟩ :=
    obstruction h
  apply average (r := r) (P := P) hn ha hd hb
  · have le := hg P T _ card_le_three it
    have one := single_le_sum (s := {a, b, d}) (f := r.p T) (fun i _ ↦ r.nonneg T i)
      (show b ∈ ({a, b, d} : Finset V) by simp)
    rw [hc T b ht] at one
    have := one.trans le
    rw [sum_insert (by simp [ha, hd]), sum_pair hb] at this
    linarith
  · intro j hj
    simp only [mem_insert, mem_singleton, not_or] at hj
    change j ≠ a ∧ j ≠ b ∧ j ≠ d at hj
    have l := concede hc hg hu fu hd.symm ha.symm hj.2.2.symm hj.2.1.symm hj.1
    have u := concede hc hg hw fw hd hb hj.1.symm hj.2.1.symm hj.2.2
    linarith [r.nonneg P b]

end Triple
end ScheduleCollusion
