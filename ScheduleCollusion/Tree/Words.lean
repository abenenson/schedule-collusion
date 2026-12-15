module

public import ScheduleCollusion.Tree.Check
public import ScheduleCollusion.Model
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card

/-!
# Parent arrays and outcome words

The zeroth player is the root. Match j joins player j+1 to its parent.
A checked header puts the parent strictly before the child. Outcome words
have one bit per match, with a set bit denoting a victory by the child.
-/

@[expose] public section

namespace ScheduleCollusion.Tree.Table

variable {t : Table}

instance (t : Table) : NeZero t.size := ⟨Nat.succ_ne_zero _⟩

abbrev Vertex (t : Table) := Fin t.size
abbrev Match (t : Table) := Fin t.parents.length
abbrev Word (t : Table) := Fin t.count

/-- The undirected graph of the parent array. -/
def graph (t : Table) : SimpleGraph t.Vertex :=
  SimpleGraph.fromRel fun i j ↦ j.val ≠ 0 ∧ t.parent (j.val - 1) = i.val

instance (t : Table) : DecidableRel t.graph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧
    ((j.val ≠ 0 ∧ t.parent (j.val - 1) = i.val) ∨ (i.val ≠ 0 ∧ t.parent (i.val - 1) = j.val))))

theorem header_iff : t.header = true ↔
    0 < t.den ∧ ∀ j < t.parents.length, t.parent j ≤ j := by
  simp [header]

/-- The child endpoint of a match. -/
def child (j : t.Match) : t.Vertex := ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

/-- The other endpoint of a match in a valid parent array. -/
def up (h : t.header = true) (j : t.Match) : t.Vertex :=
  ⟨t.parent j.val, lt_of_le_of_lt ((header_iff.mp h).2 j.val j.isLt)
    (lt_trans j.isLt (Nat.lt_succ_self _))⟩

theorem up_lt (h : t.header = true) (j : t.Match) : up h j < child j := by
  exact Nat.lt_succ_of_le ((header_iff.mp h).2 _ j.isLt)

theorem endpoints (h : t.header = true) {x y : t.Vertex} :
    t.graph.Adj x y ↔ ∃ j : t.Match, (x = up h j ∧ y = child j) ∨
      (x = child j ∧ y = up h j) := by
  have one (a b : t.Vertex) (hb : b.val ≠ 0) (he : t.parent (b.val - 1) = a.val) :
      ∃ j : t.Match, a = up h j ∧ b = child j := by
    have lt : b.val < t.parents.length + 1 := b.isLt
    exact ⟨⟨b.val - 1, by omega⟩, Fin.ext he.symm, Fin.ext (Nat.sub_add_cancel
      (Nat.one_le_iff_ne_zero.mpr hb)).symm⟩
  rw [graph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, ⟨hn, he⟩ | ⟨hn, he⟩⟩
    · obtain ⟨j, hj⟩ := one _ _ hn he
      exact ⟨j, .inl hj⟩
    · obtain ⟨j, hj⟩ := one _ _ hn he
      exact ⟨j, .inr hj.symm⟩
  · rintro ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨(up_lt h j).ne, .inl ⟨Nat.succ_ne_zero _, rfl⟩⟩
    · exact ⟨(up_lt h j).ne', .inr ⟨Nat.succ_ne_zero _, rfl⟩⟩

/-- Bits give a bijection from bounded words to arbitrary binary choices at the matches. -/
noncomputable def bits (t : Table) : t.Word ≃ (t.Match → Bool) :=
  Equiv.ofBijective (fun u j ↦ u.val.testBit j.val) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro u v he
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < t.parents.length
      · exact congrFun he ⟨i, hi⟩
      have le : t.count ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (u.isLt.trans_le le), Nat.testBit_lt_two_pow (v.isLt.trans_le le)]
    · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
      rfl
  )

/-- Reverse match j in the bounded word. -/
def toggle (j : t.Match) (u : t.Word) : t.Word :=
  ⟨flip u.val j.val, by
    rw [flip, Nat.one_shiftLeft]
    exact Nat.xor_lt_two_pow u.isLt (Nat.pow_lt_pow_right (by decide) j.isLt)
  ⟩

@[simp] theorem toggle_toggle (j : t.Match) (u : t.Word) : toggle j (toggle j u) = u := by
  apply Fin.ext
  simp [toggle, flip, Nat.xor_assoc]

theorem toggle_bit (j : t.Match) (u : t.Word) :
    (toggle j u).val.testBit j.val = !u.val.testBit j.val := by
  simp [toggle, flip, Nat.one_shiftLeft]

theorem toggle_keep {j k : t.Match} (ne : j ≠ k) (u : t.Word) :
    (toggle j u).val.testBit k.val = u.val.testBit k.val := by
  have ne' : j.val ≠ k.val := fun e ↦ ne (Fin.ext e)
  simp [toggle, flip, Nat.one_shiftLeft, ne']

end ScheduleCollusion.Tree.Table
