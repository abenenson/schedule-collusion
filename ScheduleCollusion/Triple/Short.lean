module

public import ScheduleCollusion.Triple.Optimum

/-!
# The local source lottery

Splitting equally among the sources of a fixed tree component costs at most
1 − 1/d against coalitions of any size if d bounds their number. With a
single tree and at most four players, all but one player can collude.
Every source in the component must then receive at least 1 − g.
-/

@[expose] public section

noncomputable section
namespace ScheduleCollusion.Triple

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {c : G.ConnectedComponent}

/-- Sources inside the specified tree component. -/
def unbeaten (c : G.ConnectedComponent) (T : Outcome G) := univ.filter (fun i ↦ loss c T i = 0)

theorem member {T : Outcome G} {i : V} :
    i ∈ unbeaten c T ↔ i ∈ c.supp ∧ IsSource T i := by
  rw [unbeaten, mem_filter, and_iff_right (mem_univ i), loss]
  split <;> simp_all only [zero_losses, true_and, false_and, one_ne_zero]

theorem in_tree (ht : c.toSimpleGraph.IsTree) {T : Outcome G} {i : V}
    (hi : UniqueSource T i) : i ∈ c.supp := by
  obtain ⟨j, hj⟩ := zero_exists ht T
  exact hi.2 j (source_of_zero hj) ▸ (member.mp (mem_filter.mpr ⟨mem_univ _, hj⟩)).1

/-- Unless the tree is a singleton, at least one vertex in it has lost. -/
theorem count_lt (ht : c.toSimpleGraph.IsTree) (T : Outcome G) :
    (unbeaten c T).card ≤ 1 ∨ (unbeaten c T).card < c.supp.ncard := by
  let A := unbeaten c T
  have sub : A ⊆ c.supp.toFinset :=
    fun _ ha ↦ Set.mem_toFinset.mpr (member.mp ha).1
  by_cases eq : A = c.supp.toFinset
  · left
    have e (i : V) : loss c T i = if i ∈ A then 0 else 1 := by
      split
      · exact (mem_filter.mp ‹i ∈ A›).2
      · have hn : i ∉ c.supp := fun hi ↦ ‹i ∉ A› (eq.symm ▸ Set.mem_toFinset.mpr hi)
        exact ite_eq_right hn
    have z := loss_sum ht T
    have eq' (i : V) : loss c T i = if i ∈ Aᶜ then 1 else 0 := by simp [e]
    simp only [eq', sum_boole, filter_mem_eq_inter, univ_inter, card_compl] at z
    norm_cast at z
    have := card_le_univ A
    change A.card ≤ 1
    omega
  · right
    rw [Set.ncard_eq_toFinset_card']
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, eq⟩)

theorem local_split (ht : c.toSimpleGraph.IsTree) (k d : ℕ) (hd : 1 ≤ d)
    (cap : ∀ T, (unbeaten c T).card ≤ d) :
    ∃ r : Rule G, SourceConsistent r ∧ MonotoneRule r ∧
      (∀ T i, r.p T i = (if i ∈ unbeaten c T then 1 else 0) / (unbeaten c T).card) ∧
      Gain r k (1 - 1 / (d : ℝ)) := by
  have pos (T : Outcome G) : 0 < ((unbeaten c T).card : ℝ) := by
    obtain ⟨i, hi⟩ := zero_exists ht T
    exact_mod_cast card_pos.mpr (show (unbeaten c T).Nonempty from
      ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)
  let r : Rule G := {
    p := fun T i ↦ (if i ∈ unbeaten c T then 1 else 0) / ((unbeaten c T).card : ℝ)
    nonneg := fun _ _ ↦ by split <;> positivity
    sum_one := fun T ↦ by simp [← sum_div, div_self (pos T).ne'] }
  refine ⟨r, ?_, ?_, fun _ _ ↦ rfl, ?_⟩
  · intro T i hi
    have h : unbeaten c T = {i} := eq_singleton_iff_unique_mem.mpr
      ⟨member.mpr ⟨in_tree ht hi, hi.1⟩, fun j hj ↦ hi.2 _ (member.mp hj).2⟩
    simp [r, h]
  · intro T U i j hf
    have hi : i ∉ unbeaten c U := fun h ↦ (member.mp h).2 j hf.2.1
    simpa [r, hi] using r.nonneg T i
  intro T U S _ hi
  have nn := sum_nonneg (s := S) (fun i _ ↦ r.nonneg T i)
  have tot (P : Outcome G) : (∑ i ∈ S, r.p P i) + ∑ i ∈ Sᶜ, r.p P i = 1 :=
    (sum_add_sum_compl _ _).trans (r.sum_one _)
  by_cases ho : ∃ j ∉ S, j ∈ unbeaten c U
  · obtain ⟨j, hj, hm⟩ := ho
    have le := single_le_sum (f := r.p U) (fun i _ ↦ r.nonneg U i) (mem_compl.mpr hj)
    have hj' : 1 / (d : ℝ) ≤ r.p U j := by
      simpa [r, hm] using one_div_le_one_div_of_le (pos U)
        (show ((unbeaten c U).card : ℝ) ≤ d by exact_mod_cast cap U)
    linarith [tot U]
  push Not at ho
  have eq (P : Outcome G) (hp : ∀ j ∉ S, j ∉ unbeaten c P) : ∑ i ∈ S, r.p P i = 1 := by
    rw [← r.sum_one P]
    exact sum_subset (subset_univ _) fun j _ hj ↦ by simp [r, hp j hj]
  have ht' : ∀ j ∉ S, j ∉ unbeaten c T := by
    intro j hj hm
    exact ho j hj (mem_filter.mpr ⟨mem_univ _, (loss_outside c hi hj).symm.trans
      (mem_filter.mp hm).2⟩)
  rw [eq T ht', eq U ho]
  have le : (1 : ℝ) ≤ d := by exact_mod_cast hd
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) le]

theorem local_upper (ht : c.toSimpleGraph.IsTree) (k d : ℕ) (hd : 1 ≤ d)
    (cap : ∀ T, (unbeaten c T).card ≤ d) :
    1 - 1 / (d : ℝ) ∈ monotoneBounds G k := by
  obtain ⟨r, hc, hm, _, hg⟩ := local_split ht k d hd cap
  exact ⟨r, hc, hm, hg⟩

theorem short_lower (ht : c.toSimpleGraph.IsTree)
    (ho : ∀ d : G.ConnectedComponent, d.toSimpleGraph.IsTree → d = c)
    (hn : Fintype.card V ≤ 4) {r : Rule G} {g : ℝ}
    (hc : SourceConsistent r) (hg : Gain r 3 g) (T : Outcome G) :
    ((unbeaten c T).card : ℝ) * (1 - g) ≤ 1 := by
  have le (i : V) (hi : i ∈ unbeaten c T) : 1 - g ≤ r.p T i := by
    obtain ⟨h, hs⟩ := member.mp hi
    obtain ⟨U, hu⟩ := root_outcome ht ho h
    have he : Internal U T ({i}ᶜ : Finset V) := by
      intro x y a b
      exact ⟨mem_compl.mpr fun e ↦ hs y ((mem_singleton.mp e) ▸ b),
        mem_compl.mpr fun e ↦ hu.1 x ((mem_singleton.mp e) ▸ a)⟩
    have f (P : Outcome G) := (sum_add_sum_compl {i} (r.p P)).trans (r.sum_one P)
    simp only [sum_singleton] at f
    have h' := hg _ _ _ (by rw [card_compl, card_singleton]; omega) he
    linarith [f T, f U, hc U i hu]
  have h := (sum_le_sum le).trans (sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun i _ _ ↦ r.nonneg T i))
  rw [sum_const, nsmul_eq_mul, r.sum_one] at h
  exact h

end ScheduleCollusion.Triple
end
