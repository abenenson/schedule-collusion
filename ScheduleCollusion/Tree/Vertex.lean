module

public import ScheduleCollusion.Tree.Local

/-!
# Joining two zero rules at a common vertex

The auxiliary measure replaces the missing mass on the first side.
Both formulas give the product of the root probabilities at the shared
vertex. Thus each edge sum can be checked entirely on its own side.
-/

@[expose] public section

noncomputable section
namespace ScheduleCollusion.Tree

open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {A B : Finset V} {T : Outcome G}
  {r i j : V}

private theorem root_only (ht : G.IsAcyclic) (hr : r ∈ B)
    (hi : A ∩ B = {r}) (hc : ∀ i ∈ A, ∀ j ∈ B, G.Adj i j → i = r ∨ j = r)
    (hs : UniqueOn T (A ∪ B) i) (ha : i ∈ A) :
    UniqueOn T A i ∧ UniqueOn T B r := by
  have both (x : V) (hx : x ∈ A) (hy : x ∈ B) : x = r :=
    mem_singleton.mp (hi ▸ mem_inter.mpr ⟨hx, hy⟩)
  have right (j : V) (hj : SourceOn T B j) : j = r := by
    by_contra hn
    suffices j = i from hn (both j (this.symm ▸ ha) hj.1)
    apply hs.2
    refine ⟨mem_union_right _ hj.1, ?_⟩
    intro a hm h
    rcases mem_union.mp hm with hm | hm
    · have e := (hc a hm j hj.1 (Outcome.scheduled h)).resolve_right hn
      exact hj.2 a (e.symm ▸ hr) h
    exact hj.2 a hm h
  obtain ⟨b, hb⟩ := source_on ht T ⟨r, hr⟩
  have hroot : SourceOn T B r := right b hb ▸ hb
  refine ⟨⟨⟨ha, fun j hj ↦ hs.1.2 j (mem_union_left _ hj)⟩, ?_⟩, hroot, right⟩
  intro j hj
  apply hs.2
  refine ⟨mem_union_left _ hj.1, ?_⟩
  intro a hm h
  rcases mem_union.mp hm with hm | hm
  · exact hj.2 a hm h
  rcases hc j hj.1 a hm (Outcome.scheduled h).symm with e | e
  · exact hroot.2 a hm (e ▸ h)
  · have hmem : r ∈ A ∩ B := hi.symm ▸ mem_singleton_self r
    exact hj.2 a (e.symm ▸ (mem_inter.mp hmem).1) h

private theorem exterior (hi : A ∩ B = {r}) (he : G.Adj i j) (ha : i ∈ A) (hb : j ∈ A) :
    i ∉ B ∨ j ∉ B := by
  by_contra! h
  have hi' : i ∈ A ∩ B := mem_inter.mpr ⟨ha, h.1⟩
  have hj' : j ∈ A ∩ B := mem_inter.mpr ⟨hb, h.2⟩
  rw [hi, mem_singleton] at hi' hj'
  exact he.ne (hi'.trans hj'.symm)

/-- Glue at a single vertex using the auxiliary measure on one side.
No edge may run between the two sides away from the shared vertex. -/
theorem vertex_join (ht : G.IsAcyclic) (hi : A ∩ B = {r})
    (hc : ∀ i ∈ A, ∀ j ∈ B, G.Adj i j → i = r ∨ j = r)
    (pa : Joinable G A r) (pb : ZeroOn G B) : ZeroOn G (A ∪ B) := by
  obtain ⟨P, H, hh, hz, hsum⟩ := pa
  obtain ⟨Q⟩ := pb
  have hr : r ∈ A ∩ B := by rw [hi]; simp
  obtain ⟨ra, rb⟩ := mem_inter.mp hr
  have hi' := (inter_comm B A).trans hi
  have hc' : ∀ j ∈ B, ∀ i ∈ A, G.Adj j i → j = r ∨ i = r :=
    fun j hj i hi e ↦ (hc i hi j hj e.symm).symm
  let p := fun (T : Outcome G) (i : V) ↦
    if i ∈ A then Q.p T r * P.p T i + (1 - Q.p T r) * H T i else P.p T r * Q.p T i
  have left (T : Outcome G) (i : V) (ha : i ∈ A) :
      p T i = Q.p T r * P.p T i + (1 - Q.p T r) * H T i := ite_eq_left ha
  have right (T : Outcome G) (i : V) (hb : i ∈ B) : p T i = P.p T r * Q.p T i := by
    by_cases ha : i ∈ A
    · have he := mem_inter.mpr ⟨ha, hb⟩
      rw [hi, mem_singleton] at he
      rw [he, left T r ra, hz, mul_zero, add_zero, mul_comm]
    exact ite_eq_right ha
  refine ⟨p, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro T i hm
    rcases mem_union.mp hm with h | h
    · rw [left T i h]
      exact add_nonneg (mul_nonneg (Q.stable.nonneg T _ rb) (P.stable.nonneg T i h))
        (mul_nonneg (sub_nonneg.mpr (Q.le_one T rb)) (hh.nonneg T i h))
    rw [right T i h]
    exact mul_nonneg (P.stable.nonneg T _ ra) (Q.stable.nonneg T i h)
  · intro T U i j hf hmi hmj
    have e := Outcome.scheduled hf.1
    have sides : (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B) := by
      rcases mem_union.mp hmi with ai | bi <;> rcases mem_union.mp hmj with aj | bj
      · exact .inl ⟨ai, aj⟩
      · rcases hc i ai j bj e with rfl | rfl <;> tauto
      · rcases hc' i bi j aj e with rfl | rfl <;> tauto
      · exact .inr ⟨bi, bj⟩
    rcases sides with ⟨ai, aj⟩ | ⟨bi, bj⟩
    · simp only [left _ i ai, left _ j aj, Q.stable.fixed hf (exterior hi e ai aj)]
      rw [add_add_add_comm, ← mul_add, ← mul_add, P.stable.flip hf ai aj, hh.flip hf ai aj,
        mul_add, mul_add, add_add_add_comm]
    rw [right _ i bi, right _ j bj, right _ i bi, right _ j bj,
      P.stable.fixed hf (exterior hi' e bi bj), ← mul_add, ← mul_add, Q.stable.flip hf bi bj]
  · intro T U i j hf hn
    have na := hn.imp (mt (mem_union_left _)) (mt (mem_union_left _))
    have nb := hn.imp (mt (mem_union_right _)) (mt (mem_union_right _))
    funext x
    simp only [p, P.stable.fixed hf na, Q.stable.fixed hf nb, hh.fixed hf na]
  · intro T
    have he := sum_union_inter (s₁ := A) (s₂ := B) (f := p T)
    rw [hi, sum_singleton, right T r rb, sum_congr rfl (left T),
      sum_congr (s₁ := B) rfl (right T), sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      P.total, Q.total, hsum] at he
    rw [eq_sub_iff_add_eq.mpr he]
    ring
  · intro T i hs
    rcases mem_union.mp hs.1.1 with h | h
    · obtain ⟨ha, hb⟩ := root_only ht rb hi hc hs h
      rw [left T i h, P.forced ha, Q.forced hb]
      ring
    rw [union_comm] at hs
    obtain ⟨hb, ha⟩ := root_only ht ra hi' hc' hs h
    rw [right T i h, Q.forced hb, P.forced ha, one_mul]

end ScheduleCollusion.Tree
end
