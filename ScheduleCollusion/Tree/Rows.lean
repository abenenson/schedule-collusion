module

public import ScheduleCollusion.Tree.Orientation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.List.Range

/-!
# Interpreting the integer checks

A checked table includes every index below its row count, including
a possibly incomplete final block. Its list of unbeaten indices agrees
with the graph-theoretic source predicate.
-/

@[expose] public section

namespace ScheduleCollusion.Tree.Table

open Finset

variable {t : Table}

/-- Convert a list sum in the checker to a sum indexed by bounded integers. -/
theorem range_sum {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [sum_fin_eq_sum_range, ← List.sum_toFinset f List.nodup_range]
  have eq : (List.range n).toFinset = range n := by ext; simp
  rw [eq]
  exact sum_congr rfl fun i hi ↦ by rw [dite_eq_left (mem_range.mp hi)]

private theorem batches_iff (n : ℕ) :
    t.batches n = true ↔ t.header = true ∧ ∀ b < n, t.block b = true := by
  induction n with
  | zero => simp [batches]
  | succ n ih => simp only [batches, Bool.and_eq_true, ih, Nat.forall_lt_succ_right, and_assoc]

theorem check_header (ht : t.check = true) : t.header = true := by
  exact ((batches_iff _).mp ht).1

theorem check_row (ht : t.check = true) (u : t.Word) : t.valid u.val = true := by
  have hu : u.val < t.count := u.isLt
  have h := ((batches_iff _).mp ht).2 (u.val / 32) (by omega)
  simp only [block, List.all_eq_true, List.mem_range] at h
  have e := h (u.val % 32) (by omega)
  rwa [show u.val / 32 * 32 + u.val % 32 = u.val by omega] at e

theorem source_iff (h : t.header = true) (u : t.Word) (i : t.Vertex) :
    IsSource (play h u) i ↔ i.val ∈ t.sources u.val := by
  have eq : i.val ∈ t.sources u.val ↔
      ∀ j < t.parents.length, t.loser u.val j ≠ i.val := by
    simp [sources, i.isLt, Bool.eq_false_iff]
  rw [eq]
  constructor
  · intro hs j hj he
    let k : t.Match := ⟨j, hj⟩
    have ha : lost h u k = i := Fin.ext ((lost_val h u k).trans he)
    exact hs _ (ha ▸ match_result h u k)
  · rintro hs a ⟨j, _, rfl⟩
    exact hs j.val j.isLt (lost_val h u j).symm

theorem source_singleton (h : t.header = true) (u : t.Word) (i : t.Vertex) :
    UniqueSource (play h u) i ↔ t.sources u.val = [i.val] := by
  constructor
  · intro hi
    have him := (source_iff h u i).mp hi.1
    have only (a : ℕ) (ha : a ∈ t.sources u.val) : a = i.val := by
      have lt : a < t.size := List.mem_range.mp (List.mem_filter.mp ha).1
      exact congrArg Fin.val (hi.2 ⟨a, lt⟩ ((source_iff h u _).mpr ha))
    have nodup : (t.sources u.val).Nodup := List.nodup_range.filter _
    generalize t.sources u.val = l at him only nodup ⊢
    cases l with
    | nil => simp at him
    | cons a l =>
      have eq := only a (by simp)
      subst a
      have emp : l = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro b hb
        obtain rfl := only b (List.mem_cons_of_mem _ hb)
        exact (List.nodup_cons.mp nodup).1 hb
      rw [emp]
  · intro hs
    refine ⟨(source_iff h u _).mpr (by simp [hs]), fun j hj ↦ Fin.ext ?_⟩
    simpa [hs] using (source_iff h u j).mp hj

/-- At a row with a unique source the corresponding numerator is the denominator. -/
theorem forced (ht : t.check = true) (u : t.Word) (i : t.Vertex)
    (hi : UniqueSource (play (check_header ht) u) i) : t.pay u.val i.val = t.den := by
  have eq := (source_singleton _ u i).mp hi
  have row := check_row ht u
  simp only [valid, Bool.and_eq_true, eq, beq_iff_eq] at row
  exact row.1.1.2

theorem total (ht : t.check = true) (u : t.Word) :
    ∑ i : t.Vertex, t.pay u.val i.val = t.den := by
  have row := check_row ht u
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at row
  exact (range_sum _ _).symm.trans row.1.1.1

theorem auxiliary_row (ht : t.check = true) (hj : t.join = true) (u : t.Word) :
    t.pay u.val t.size = 0 ∧
    (∑ i : t.Vertex, t.pay u.val (t.size + i.val)) + t.pay u.val 0 = t.den := by
  have row := check_row ht u
  simp only [valid, hj, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    range_sum] at row
  exact row.1.2

theorem comparisons (ht : t.check = true) (u : t.Word) (j : t.Match) :
    t.pair (toggle j u).val j.val 0 ≤ t.pair u.val j.val 0 + t.gain ∧
    (t.join = true → t.pair (toggle j u).val j.val t.size = t.pair u.val j.val t.size) := by
  have row := check_row ht u
  simp only [valid, Bool.and_eq_true, List.all_eq_true, List.mem_range] at row
  have he := row.2 j.val j.isLt
  simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at he
  exact ⟨he.1, fun hj ↦ he.2.resolve_left (by simp [hj])⟩

end ScheduleCollusion.Tree.Table
