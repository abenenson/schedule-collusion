module

public import ScheduleCollusion.Triple.Short

/-!
# Classification of triples in the presence of a tree component
-/

@[expose] public section

noncomputable section
namespace ScheduleCollusion

open SimpleGraph Finset Triple
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {g : ℝ}

private theorem both (hu : g ∈ monotoneBounds G k)
    (hl : ∀ r : Rule G, SourceConsistent r → ∀ a, Gain r k a → g ≤ a) :
    IsLeast (bounds G k) g ∧ IsLeast (monotoneBounds G k) g := by
  obtain ⟨r, hc, hm, hg⟩ := hu
  exact ⟨⟨⟨r, hc, hg⟩, fun _ ⟨q, h, ha⟩ ↦ hl q h _ ha⟩,
    ⟨r, hc, hm, hg⟩, fun _ ⟨q, h, _, ha⟩ ↦ hl q h _ ha⟩

/-- With multiple trees or a sole tree on at most two vertices, every coalition
size admits a zero guarantee, even for monotone rules. -/
theorem alpha_tree_trivial (h : ∃ c : G.ConnectedComponent, c.toSimpleGraph.IsTree)
    (hs : ¬ SoleTree G) (k : ℕ) :
    IsLeast (bounds G k) 0 ∧ IsLeast (monotoneBounds G k) 0 := by
  apply both _ (fun _ _ _ ha ↦ ha.nonneg)
  obtain ⟨c, ht⟩ := h
  by_cases hn : 3 ≤ c.supp.ncard
  · obtain ⟨x⟩ := ht.connected.nonempty
    let r : Rule G := {
      p := fun _ i ↦ if x.val = i then 1 else 0
      nonneg := fun _ _ ↦ by split <;> norm_num
      sum_one := fun _ ↦ by simp }
    refine ⟨r, ?_, fun _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_add_of_nonneg_right le_rfl⟩
    intro T i hi
    exact (hs ⟨c, ht, hn, fun d hd ↦
      ConnectedComponent.eq_of_common_vertex (in_tree hd hi) (in_tree ht hi)⟩).elim
  have cap (T : Outcome G) : (unbeaten c T).card ≤ 1 :=
    (count_lt ht T).elim id fun lt ↦ by omega
  simpa using local_upper ht k 1 le_rfl cap

/-- In a field of at most four players with a sole tree of order at least
three, this distinguishes the three-leaf star from the two paths. -/
def threeUnbeaten (G : SimpleGraph V) : Prop :=
  ∃ (c : G.ConnectedComponent) (_ : c.toSimpleGraph.IsTree) (T : Outcome G),
    3 ≤ (unbeaten c T).card

/-- The price on the tree-component domain. In the sole-tree case the order
used in the large-field formula includes all players on cyclic components. -/
def treeTriplePrice (G : SimpleGraph V) : ℝ :=
  if SoleTree G then
    if 5 ≤ Fintype.card V then triplePrice (Fintype.card V)
    else if threeUnbeaten G then 2 / 3 else 1 / 2
  else 0

private theorem two_unbeaten (hs : SoleTree G) {c : G.ConnectedComponent}
    (ht : c.toSimpleGraph.IsTree) : ∃ T, 2 ≤ (unbeaten c T).card := by
  obtain ⟨T, a, b, d, ab, ne, bd, _, ⟨P, hp, fp⟩, ⟨Q, hq, fq⟩⟩ :=
    obstruction hs
  refine ⟨T, one_lt_card.mpr ⟨a, member.mpr ⟨in_tree ht hp, fp.source hp.1 ab⟩,
    d, member.mpr ⟨in_tree ht hq, fq.source hq.1 bd.symm⟩, ne⟩⟩

/-- Complete triple classification when at least one connected component is
a tree. The unrestricted and monotone optima coincide throughout this domain. -/
theorem alpha_triples_of_tree_component
    (h : ∃ c : G.ConnectedComponent, c.toSimpleGraph.IsTree) :
    IsLeast (bounds G 3) (treeTriplePrice G) ∧
    IsLeast (monotoneBounds G 3) (treeTriplePrice G) := by
  unfold treeTriplePrice
  split
  · rename_i hs
    split
    · rename_i hn
      exact ⟨alpha_tree_triples hs hn, alpha_tree_triples_monotone hs hn⟩
    rename_i hn
    have hs' := hs
    obtain ⟨c, ht, _, ho⟩ := hs'
    split
    · rename_i yes
      obtain ⟨d, hd, T, hT⟩ := yes
      obtain rfl := ho d hd
      have cap (U : Outcome G) : (unbeaten d U).card ≤ 3 := by
        have le := Set.ncard_le_card (s := d.supp)
        rw [Nat.card_eq_fintype_card] at le
        have := count_lt hd U
        omega
      apply both
      · convert local_upper hd 3 3 (by decide) cap using 1
        norm_num
      intro r hc g hg
      have le := short_lower hd ho (by omega) hc hg T
      rw [le_antisymm (cap T) hT] at le
      norm_num at le
      linarith
    · rename_i no
      have cap (U : Outcome G) : (unbeaten c U).card ≤ 2 := by
        by_contra! lt
        exact no ⟨c, ht, U, lt⟩
      apply both
      · convert local_upper ht 3 2 (by decide) cap using 1
        norm_num
      intro r hc g hg
      obtain ⟨T, hT⟩ := two_unbeaten hs ht
      have le := short_lower ht ho (by omega) hc hg T
      rw [le_antisymm (cap T) hT] at le
      norm_num at le
      linarith
  exact alpha_tree_trivial h ‹_› _

end ScheduleCollusion
end
