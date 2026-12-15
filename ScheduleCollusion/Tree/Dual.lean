module

public import ScheduleCollusion.Tree.Sound
public import ScheduleCollusion.Triple.Lower

/-!
# Soundness of the weighted lower certificates

Weight each directed comparison by the corresponding nonnegative integer.
Changing variables by the bit-toggle involution gives the checked signed
coefficient on each probability. At an unforced row the minimum coefficient
bounds the row contribution. At a forced row only the winner contributes.
-/

@[expose] public section

namespace ScheduleCollusion.Tree.Table

open Finset

variable {t : Table} (h : t.header = true) {r : Rule t.graph} {a : ℝ}

private theorem row_floor (hc : SourceConsistent r) (u : t.Word) :
    (t.floorCoeff u.val : ℝ) ≤
      ∑ i : t.Vertex, (t.coeff u.val i.val : ℝ) * r.p (play h u) i := by
  unfold floorCoeff
  split
  · rename_i j hj
    have lt : j < t.size :=
      List.mem_range.mp (List.mem_filter.mp
        (show j ∈ t.sources u.val by rw [hj]; simp)).1
    let i : t.Vertex := ⟨j, lt⟩
    have hi := (source_singleton h u i).mpr hj
    rw [sum_eq_single i, hc _ _ hi, mul_one]
    · intro b _ hb
      rw [hc.zero hi hb, mul_zero]
    · simp
  · let L := (List.range t.size).map (t.coeff u.val)
    let c := L.foldl min (t.coeff u.val 0)
    have le (i : t.Vertex) : (c : ℝ) ≤ t.coeff u.val i.val := by
      have hm : t.coeff u.val i.val ∈ L :=
        List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
      have hi : c ≤ t.coeff u.val i.val := by
        rw [show c = _ from List.foldl_min_eq_min (List.ne_nil_of_mem hm)]
        exact le_trans inf_le_right (List.min_le_of_mem hm)
      exact_mod_cast hi
    have hl := sum_le_sum (s := univ) fun i _ ↦
      mul_le_mul_of_nonneg_right (le i) (r.nonneg (play h u) i)
    rw [← mul_sum, r.sum_one, mul_one] at hl
    exact hl

private def joint (r : Rule t.graph) (u : t.Word) (j : t.Match) :=
  r.p (play h u) (up h j) + r.p (play h u) (child j)

private def w (u : t.Word) (j : t.Match) := (t.weight u.val j.val : ℝ)

private theorem expand (r : Rule t.graph) (u : t.Word) :
    (∑ i : t.Vertex, (t.coeff u.val i.val : ℝ) * r.p (play h u) i) =
      ∑ j : t.Match, (w (toggle j u) j - w u j) * joint h r u j := by
  simp only [coeff, range_sum, Int.cast_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  let p := r.p (play h u)
  let d := w (toggle j u) j - w u j
  calc
    _ = ∑ i : t.Vertex, ((if up h j = i then d * p i else 0) +
        (if child j = i then d * p i else 0)) := by
      apply sum_congr rfl
      intro i _
      have hu : t.parent j.val = i.val ↔ up h j = i :=
        ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
      have hv : j.val + 1 = i.val ↔ child j = i :=
        ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
      simp only [Bool.or_eq_true, beq_iff_eq, hu, hv]
      have ne := (up_lt h j).ne
      by_cases hi : up h j = i
      · have hn : child j ≠ i := fun e ↦ ne (hi.trans e.symm)
        simp [hi, hn, d, w, toggle, p]
      by_cases hj : child j = i <;> simp [hi, hj, d, w, toggle, p]
    _ = _ := by
      rw [sum_add_distrib, sum_ite_eq, sum_ite_eq, ite_eq_left (mem_univ _),
        ite_eq_left (mem_univ _), ← mul_add]
      rfl

private theorem step (hg : PairGain r a) (u : t.Word) (j : t.Match) :
    joint h r (toggle j u) j ≤ joint h r u j + a := by
  have le := hg.2 _ _ _ _ (flip_match h u j)
  unfold joint
  unfold won lost at le
  split at le <;> linarith

private theorem weighted (hg : PairGain r a) (j : t.Match) :
    (∑ u : t.Word, (w (toggle j u) j - w u j) * joint h r u j) ≤
      ∑ u : t.Word, w u j * a := by
  let e : t.Word ≃ t.Word := ⟨toggle j, toggle j, toggle_toggle j, toggle_toggle j⟩
  have eq := e.sum_comp (fun u ↦ w (toggle j u) j * joint h r u j)
  change ∑ u, w (toggle j (toggle j u)) j * joint h r (toggle j u) j = _ at eq
  simp only [toggle_toggle] at eq
  simp only [sub_mul, sum_sub_distrib, ← eq]
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro u _
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith [step h hg u j]) (by unfold w; positivity)

include h in
private theorem aggregate (hc : SourceConsistent r) (hg : PairGain r a) :
    ∑ u : t.Word, (t.floorCoeff u.val : ℝ) ≤ t.cost * a := by
  have le := sum_le_sum (s := univ) fun u _ ↦ row_floor h hc u
  simp only [expand h] at le
  apply le.trans
  rw [sum_comm]
  apply le_trans (sum_le_sum (s := univ) fun j _ ↦ weighted h hg j)
  rw [sum_comm]
  simp only [cost, range_sum, Nat.cast_sum, sum_mul, w, le_refl]

/-- Every source-consistent rule on the parent-array graph is subject
to the bound certified by a successful dual check. -/
theorem force (t : Table) (ht : t.checkDual = true) {r : Rule t.graph} {a : ℝ}
    (hc : SourceConsistent r) (hg : Gain r 2 a) : (t.gain : ℝ) / t.den ≤ a := by
  simp only [checkDual, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨h, hp⟩, le⟩ := ht
  have hd : (0 : ℝ) < t.den := by exact_mod_cast (header_iff.mp h).1
  have hcst : (0 : ℝ) < t.cost := by exact_mod_cast hp
  have he := aggregate h hc ((pairGain_iff r a).mpr hg)
  rw [range_sum] at le
  have hl : (t.gain : ℝ) * t.cost ≤ (∑ u : t.Word, (t.floorCoeff u.val : ℝ)) * t.den := by
    exact_mod_cast le
  rw [div_le_iff₀ hd, ← mul_le_mul_iff_of_pos_right hcst]
  exact hl.trans ((mul_le_mul_of_nonneg_right he hd.le).trans_eq (by ring))

end ScheduleCollusion.Tree.Table
