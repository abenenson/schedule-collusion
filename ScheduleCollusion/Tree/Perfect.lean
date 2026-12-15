module

public import ScheduleCollusion.Tree.Dispatch
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Monotone zero rules on trees with perfect matchings

Cut any edge outside the matching. Both connected parts are still
matched internally. At a single matched edge the winner is forced.
-/

public section

namespace ScheduleCollusion.Tree

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
  {S A B : Finset V} {u v : V}

private def ClosedPairs (M : G.Subgraph) (S : Finset V) :=
  ∀ i ∈ S, ∀ j, M.Adj i j → j ∈ S

private theorem Cut.closed (c : Cut G S A B u v) (hc : ClosedPairs M S)
    (hn : ¬ M.Adj u v) : ClosedPairs M A := by
  intro i hi j e
  have hj := hc i (c.part.symm ▸ mem_union_left _ hi) j e
  rw [c.part] at hj
  refine (mem_union.mp hj).resolve_right fun h ↦ ?_
  obtain ⟨rfl, rfl⟩ := c.only _ hi _ h (M.adj_sub e)
  exact hn e

private theorem matched_size (hm : M.IsPerfectMatching) (hc : ClosedPairs M S)
    (hu : u ∈ S) : 2 ≤ S.card := by
  obtain ⟨v, e, _⟩ := Subgraph.isPerfectMatching_iff.mp hm u
  exact one_lt_card.mpr ⟨u, hu, v, hc u hu v e, (M.adj_sub e).ne⟩

private theorem matched_rule (ht : G.IsAcyclic) (hm : M.IsPerfectMatching)
    (hs : Linked G S) (hc : ClosedPairs M S) (hu : u ∈ S) :
    ∃ P : LocalRule G S, P.Monotone := by
  induction hn : S.card using Nat.strong_induction_on generalizing S u with
  | ind n ih =>
    by_cases ex : ∃ i ∈ S, ∃ j ∈ S, G.Adj i j ∧ ¬ M.Adj i j
    · obtain ⟨i, hi, j, hj, e, ne⟩ := ex
      obtain ⟨A, B, c⟩ := cut_edge ht hi hj e
      have a := c.closed hc ne
      have b := c.symm.closed hc (fun h ↦ ne h.symm)
      obtain ⟨P, hp⟩ := ih _ (hn ▸ c.smaller) (c.linked hs) a c.left rfl
      obtain ⟨Q, hq⟩ := ih _ (hn ▸ c.symm.smaller) (c.symm.linked hs) b c.right rfl
      obtain ⟨R, hr⟩ := bridge_rule ht c.left c.right (matched_size hm a c.left)
        (matched_size hm b c.right) c.disj e c.only P Q
      rw [c.part]
      exact ⟨R, hr hp hq⟩
    push Not at ex
    obtain ⟨v, e, _⟩ := Subgraph.isPerfectMatching_iff.mp hm u
    have unique (i : V) {j k : V} (a : M.Adj i j) (b : M.Adj i k) : j = k :=
      (Subgraph.isPerfectMatching_iff.mp hm i).unique a b
    have step (i : V) (hi : i ∈ S) (j : V) (hj : j ∈ S) (f : G.Adj i j) :
        (i = u ∨ i = v) → (j = u ∨ j = v) := by
      rintro (rfl | rfl)
      · exact .inr (unique _ (ex i hi j hj f) e)
      exact .inl (unique _ (ex i hi j hj f) e.symm)
    have sub : S ⊆ {u, v} := by
      intro i hi
      simp only [mem_insert, mem_singleton]
      exact hs (fun j ↦ j = u ∨ j = v)
        (fun a ha b hb f ↦ ⟨step a ha b hb f, step b hb a ha f.symm⟩) u hu i hi (.inl rfl)
    have sz := le_antisymm ((card_le_card sub).trans (card_le_two)) (matched_size hm hc hu)
    obtain ⟨a, ha⟩ := linked_fits ht hs hu
    obtain ⟨P⟩ := zero_of_easy ht (show View G S a from ⟨_, ha⟩) (.inl sz)
    refine ⟨P, ?_⟩
    intro T U i j hf hi hj
    have ne := (Outcome.scheduled hf.1).ne
    have eq : S = {i, j} :=
      (eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj))
        (by rw [sz, card_pair ne])).symm
    have only (x : V) (hx : SourceOn T S x) : x = i := by
      have mem := hx.1
      rw [eq, mem_insert, mem_singleton] at mem
      exact mem.resolve_right fun h ↦ hx.2 i hi (h.symm ▸ hf.1)
    obtain ⟨x, hx⟩ := source_on ht T ⟨i, hi⟩
    rw [P.forced ⟨only x hx ▸ hx, only⟩]
    exact P.le_one U hi

/-- Every tree with a perfect matching admits a monotone zero-gain pair rule. -/
theorem alpha_perfect_monotone [Fintype V] (ht : G.IsTree) (hm : M.IsPerfectMatching) :
    IsLeast (monotoneBounds G 2) 0 := by
  obtain ⟨u⟩ := ht.connected.nonempty
  obtain ⟨P, hp⟩ := matched_rule ht.isAcyclic hm (linked_univ ht.connected)
    (fun _ _ _ _ ↦ mem_univ _) (mem_univ u)
  let r : Rule G := ⟨P.p, fun T i ↦ P.stable.nonneg T i (mem_univ i), P.total⟩
  refine ⟨⟨r, ?_, fun _ _ _ _ hf ↦ hp hf (mem_univ _) (mem_univ _),
    (pairGain_iff _ _).mp ⟨le_rfl, ?_⟩⟩, ?_⟩
  · intro T i hi
    exact P.forced ⟨⟨mem_univ _, fun j _ ↦ hi.1 j⟩,
      fun j h ↦ hi.2 j (fun a ↦ h.2 a (mem_univ _))⟩
  · intro T U i j hf
    rw [add_zero]
    exact (P.stable.flip hf (mem_univ _) (mem_univ _)).symm.le
  · rintro _ ⟨_, _, _, hg⟩
    exact hg.nonneg

end ScheduleCollusion.Tree
