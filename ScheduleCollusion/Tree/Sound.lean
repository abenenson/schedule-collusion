module

public import ScheduleCollusion.Tree.Rows

/-!
# Soundness of integer upper certificates

Divide the checked numerators by their common denominator. The auxiliary
measure, when present, vanishes at the root, has mass one minus the root
probability and preserves every pair sum under reversal.
-/

@[expose] public section

noncomputable section
namespace ScheduleCollusion.Tree

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- A second measure for joining trees at a common vertex. Its total
complements the lottery's root payment and each edge sum is invariant. -/
def Auxiliary (r : Rule G) (root : V) : Prop :=
  ∃ H : Outcome G → V → ℝ, (∀ T i, 0 ≤ H T i) ∧ (∀ T, H T root = 0) ∧
    (∀ T, ∑ i, H T i = 1 - r.p T root) ∧
    ∀ T U i j, Flip T U i j → H U i + H U j = H T i + H T j

namespace Table

variable {t : Table}

/-- The word equivalence for a valid parent array. -/
def outcomes (h : t.header = true) : t.Word ≃ Outcome t.graph :=
  Equiv.ofBijective (play h) ⟨play_injective h, represented h⟩

private def payment (h : t.header = true) (off : ℕ) (T : Outcome t.graph)
    (i : t.Vertex) : ℝ :=
  (t.pay ((outcomes h).symm T).val (off + i.val) : ℝ) / t.den

private theorem on_word (h : t.header = true) (off : ℕ) (u : t.Word) (i : t.Vertex) :
    payment h off (play h u) i = (t.pay u.val (off + i.val) : ℝ) / t.den := by
  unfold payment
  rw [show (outcomes h).symm (play h u) = u from (outcomes h).symm_apply_apply u]

private theorem payment_pair (h : t.header = true) (off : ℕ) (u v : t.Word) (j : t.Match) :
    payment h off (play h v) (won h u j) + payment h off (play h v) (lost h u j) =
      (t.pair v.val j.val off : ℝ) / t.den := by
  rw [on_word, on_word, ← add_div, ← Nat.cast_add]
  unfold won lost
  split
  · rw [add_comm (t.pay _ _)]
    rfl
  · rfl

/-- Throwing one's win cannot increase one's numerator. -/
def Throws (h : t.header = true) : Prop :=
  ∀ (u : t.Word) (j : t.Match),
    t.pay (toggle j u).val (won h u j).val ≤ t.pay u.val (won h u j).val

instance throwsDecidable (h : t.header = true) : Decidable (Throws h) := by
  unfold Throws
  infer_instance

/-- A successful check constructs a source-consistent rule with the certified
gain bound, together with an auxiliary measure for a join table. -/
theorem sound_with_throws (t : Table) (ht : t.check = true) :
    ∃ r : Rule t.graph, SourceConsistent r ∧ PairGain r ((t.gain : ℝ) / t.den) ∧
      (t.join = true → Auxiliary r 0) ∧ (Throws (check_header ht) → MonotoneRule r) := by
  let h := check_header ht
  have hd : (0 : ℝ) < t.den := by exact_mod_cast (header_iff.mp h).1
  let r : Rule t.graph := {
    p := payment h 0
    nonneg := fun _ _ ↦ by unfold payment; positivity
    sum_one := fun T ↦ by
      obtain ⟨u, rfl⟩ := represented h T
      simp only [on_word, zero_add, ← Finset.sum_div, ← Nat.cast_sum, total ht,
        div_self hd.ne'] }
  refine ⟨r, ?_, ⟨by positivity, ?_⟩, ?_, ?_⟩
  · intro T i hi
    obtain ⟨u, rfl⟩ := represented h T
    change payment h 0 (play h u) i = 1
    rw [on_word, zero_add, forced ht u i hi, div_self hd.ne']
  · intro T U i j hf
    obtain ⟨u, rfl⟩ := represented h T
    obtain ⟨v, rfl⟩ := represented h U
    obtain ⟨a, rfl, rfl, rfl⟩ := flip_word h hf
    simp only [r, payment_pair, ← add_div, ← Nat.cast_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (comparisons ht u a).1) hd.le
  · intro hj
    refine ⟨payment h t.size, fun _ _ ↦ by unfold payment; positivity, ?_, ?_, ?_⟩
    · intro T
      obtain ⟨u, rfl⟩ := represented h T
      simp only [on_word, Fin.val_zero, add_zero, (auxiliary_row ht hj u).1, Nat.cast_zero,
        zero_div]
    · intro T
      obtain ⟨u, rfl⟩ := represented h T
      rw [eq_sub_iff_add_eq]
      simp only [r, on_word, Fin.val_zero, zero_add, ← Finset.sum_div, ← Nat.cast_sum,
        ← add_div, ← Nat.cast_add, (auxiliary_row ht hj u).2, div_self hd.ne']
    · intro T U i j hf
      obtain ⟨u, rfl⟩ := represented h T
      obtain ⟨v, rfl⟩ := represented h U
      obtain ⟨a, rfl, rfl, rfl⟩ := flip_word h hf
      rw [payment_pair, payment_pair, (comparisons ht u a).2 hj]
  · intro ok T U i j hf
    obtain ⟨u, rfl⟩ := represented h T
    obtain ⟨v, rfl⟩ := represented h U
    obtain ⟨a, rfl, rfl, rfl⟩ := flip_word h hf
    simp only [r, on_word, zero_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (ok u a)) hd.le

/-- A successful check constructs a source-consistent rule with the certified
gain bound, together with an auxiliary measure for a join table. -/
theorem sound (t : Table) (ht : t.check = true) :
    ∃ r : Rule t.graph, SourceConsistent r ∧ PairGain r ((t.gain : ℝ) / t.den) ∧
      (t.join = true → Auxiliary r 0) := by
  obtain ⟨r, hc, hg, hj, _⟩ := t.sound_with_throws ht
  exact ⟨r, hc, hg, hj⟩

end Table
end ScheduleCollusion.Tree
end
