module

public import ScheduleCollusion.Triple.Model
public import ScheduleCollusion.Triple.Lower
public import ScheduleCollusion.Sources

/-!
# A tree component with an outsider

Elect the component's unique source when it has one. If it has several,
elect a fixed outsider. Reversing a match in the tree either transfers
the prize between its two endpoints or leaves both with zero.
-/

@[expose] public section

noncomputable section
namespace ScheduleCollusion.Tree

open Triple Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {c : G.ConnectedComponent} {i j z : V} {T U : Outcome G}

private def sole (f : V → ℕ) (a : V) : Prop :=
  f a = 0 ∧ ∀ b, f b = 0 → b = a

private def elect (z : V) (f : V → ℕ) : V :=
  if h : ∃ a, sole f a then h.choose else z

private theorem elect_sole {f : V → ℕ} (z : V) (h : sole f i) : elect z f = i := by
  have he : ∃ a, sole f a := ⟨i, h⟩
  rw [elect, dite_eq_left he]
  exact h.2 _ he.choose_spec.1

private theorem elect_inside (hz : z ∉ c.supp) (hi : i ∈ c.supp)
    (he : elect z (loss c T) = i) : sole (loss c T) i := by
  unfold elect at he
  split at he
  · rename_i h
    exact he ▸ h.choose_spec
  · exact (hz (he.symm ▸ hi)).elim

private theorem transfer (ht : c.toSimpleGraph.IsTree) (hi : i ∈ c.supp)
    (hf : Flip T U i j) (hs : sole (loss c T) i) : sole (loss c U) j := by
  obtain ⟨h₁, h₂⟩ := loss_move hf hi
  constructor
  · by_contra! hn
    have hl (x : V) (_ : x ∈ univ) : 1 ≤ loss c T x + if x = i then 1 else 0 := by
      by_cases he : x = i
      · simp [he]
      have hx : loss c T x ≠ 0 := fun h ↦ he (hs.2 _ h)
      omega
    have lt := sum_lt_sum hl ⟨j, mem_univ _, by omega⟩
    rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _), loss_sum ht] at lt
    simp at lt
  · intro x hx
    by_contra hn
    have hxi : x ≠ i := by rintro rfl; omega
    have he := loss_outside c (hf.internal (S := {i, j}) (by simp) (by simp))
      (i := x) (by simp [hn, hxi])
    exact hxi (hs.2 x (he.trans hx))

/-- In any disconnected schedule containing a tree component the least pair
gain is zero. This includes isolated vertices and single-edge components. -/
theorem alpha_tree_component (h : ∃ c : G.ConnectedComponent, c.toSimpleGraph.IsTree)
    (hconn : ¬ G.Connected) : IsLeast (bounds G 2) 0 := by
  obtain ⟨c, ht⟩ := h
  have out : ∃ z, z ∉ c.supp := by
    by_contra! ho
    obtain ⟨v⟩ := ht.connected.nonempty
    exact hconn (G.connected_iff_exists_forall_reachable.mpr
      ⟨v.val, fun w ↦ c.reachable_of_mem_supp v.property (ho w)⟩)
  obtain ⟨z, hz⟩ := out
  let r : Rule G := {
    p := fun T i ↦ if elect z (loss c T) = i then 1 else 0
    nonneg := fun _ _ ↦ by split <;> norm_num
    sum_one := fun _ ↦ by simp }
  refine ⟨⟨r, ?_, (pairGain_iff _ _).mp ⟨le_rfl, ?_⟩⟩, ?_⟩
  · intro T i hi
    obtain ⟨j, hj⟩ := zero_exists ht T
    have e := hi.2 j (source_of_zero hj)
    have hs : sole (loss c T) i := ⟨e ▸ hj, fun a ha ↦ hi.2 a (source_of_zero ha)⟩
    exact ite_eq_left (elect_sole z hs)
  · intro T U i j hf
    rw [add_zero]
    have adj := Outcome.scheduled hf.1
    by_cases hi : i ∈ c.supp
    · have hj := c.mem_supp_of_adj_mem_supp hi adj
      have ne : elect z (loss c U) ≠ i := fun e ↦
        source_of_zero (elect_inside hz hi e).1 j hf.2.1
      by_cases he : elect z (loss c U) = j
      · have eq := elect_sole z (transfer ht hj hf.symm (elect_inside hz hj he))
        simp [r, he, eq, adj.ne, adj.ne']
      simp [r, ne, he]
      exact add_nonneg (r.nonneg _ _) (r.nonneg _ _)
    · have hj := mt (c.mem_supp_congr_adj adj).mpr hi
      have he : loss c T = loss c U := by
        funext x
        by_cases hx : x ∈ ({i, j} : Finset V)
        · simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [loss, hi, hj]
        · exact loss_outside c (hf.internal (by simp) (by simp)) hx
      simp [r, he]
  · rintro _ ⟨_, _, hg⟩
    exact hg.nonneg

end ScheduleCollusion.Tree
end
