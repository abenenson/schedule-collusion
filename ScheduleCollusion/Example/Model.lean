module

public import ScheduleCollusion.Ledger.Two
public import ScheduleCollusion.Triple.Lower
import Mathlib.Tactic.FinCases

/-!
# The complete bipartite schedule on two and three players

A six-bit word encodes an outcome. The bit numbered 3i+j is set when
leaf j beats hub i. The ledger at size three has value two.
-/

@[expose] public section

namespace ScheduleCollusion

open SimpleGraph Finset

/-- Two hubs, three leaves, and all six matches between the parts. -/
abbrev K23 := completeBipartiteGraph (Fin 2) (Fin 3)

namespace K23

abbrev Player := Fin 2 ⊕ Fin 3
abbrev hub (i : Fin 2) : Player := .inl i
abbrev leaf (j : Fin 3) : Player := .inr j

def result (u : Fin 64) : Player → Player → Bool
  | .inl i, .inr j => !(u.val.testBit (3 * i.val + j.val))
  | .inr j, .inl i => u.val.testBit (3 * i.val + j.val)
  | _, _ => false

/-- Read a labelled orientation from the six match results. -/
def play (u : Fin 64) : Outcome K23 where
  beats a b := result u a b = true
  asymm := by
    rintro (_ | i) (_ | j) <;> simp [result]
  adj := by
    rintro (_ | i) (_ | j) <;> simp [K23, completeBipartiteGraph_adj, result]

instance (u : Fin 64) : DecidableRel (play u).beats := fun a b ↦
  inferInstanceAs (Decidable (result u a b = true))

instance (u : Fin 64) (a : Player) : Decidable (IsSource (play u) a) := by
  unfold IsSource
  infer_instance

instance (u : Fin 64) (a : Player) : Decidable (UniqueSource (play u) a) := by
  unfold UniqueSource
  infer_instance

instance (u v : Fin 64) (a b : Player) : Decidable (Flip (play u) (play v) a b) := by
  unfold Flip
  infer_instance

instance (u v : Fin 64) (S : Finset Player) : Decidable (Internal (play u) (play v) S) := by
  unfold Internal
  infer_instance

private theorem words : ∀ a b c d e f : Bool, ∃ u : Fin 64,
    u.val.testBit 0 = a ∧ u.val.testBit 1 = b ∧ u.val.testBit 2 = c ∧
    u.val.testBit 3 = d ∧ u.val.testBit 4 = e ∧ u.val.testBit 5 = f := by
  intro a b c d e f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide +kernel

theorem represented (T : Outcome K23) : ∃ u : Fin 64, play u = T := by
  classical
  let b := fun i j ↦ decide (T.beats (leaf j) (hub i))
  obtain ⟨u, h₀, h₁, h₂, h₃, h₄, h₅⟩ :=
    words (b 0 0) (b 0 1) (b 0 2) (b 1 0) (b 1 1) (b 1 2)
  have eq (i : Fin 2) (j : Fin 3) : u.val.testBit (3 * i.val + j.val) = b i j := by
    fin_cases i <;> fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅
  refine ⟨u, Outcome.ext ?_⟩
  funext x y
  apply propext
  rcases x with i | j <;> rcases y with a | d
  · have hn : ¬ T.beats (hub i) (hub a) := fun e ↦ by
      simpa [K23, completeBipartiteGraph_adj, hub] using Outcome.scheduled e
    exact iff_of_false (by simp [play, result]) hn
  · have he : K23.Adj (hub i) (leaf d) := by simp [K23, completeBipartiteGraph_adj, hub, leaf]
    have hn : (¬ T.beats (leaf d) (hub i)) ↔ T.beats (hub i) (leaf d) :=
      ⟨fun h ↦ (T.adj.mp he).resolve_right h, fun h ↦ T.asymm h⟩
    simpa [play, result, eq, b] using hn
  · simp [play, result, eq, b, hub, leaf]
  · have hn : ¬ T.beats (leaf j) (leaf d) := fun e ↦ by
      simpa [K23, completeBipartiteGraph_adj, leaf] using Outcome.scheduled e
    exact iff_of_false (by simp [play, result]) hn

end K23

open K23

/-- Two unit hub payments cover every ledger. A sourceless orientation
with disjoint marks from the two hubs attains this cost. -/
theorem K23_ledger : Kk K23 3 = 2 := by
  apply le_antisymm
  · rcases (ledger_attained K23 3).1 with h | ⟨T, w, ht, hw, eq⟩
    · rw [h]
      norm_num
    let p : Player → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
    have nn (i : Player) : 0 ≤ p i := by cases i <;> simp [p]
    have hc : Hypergraph.Cover (ledger T 3) p := by
      refine ⟨nn, ?_⟩
      rintro ⟨i, hi⟩
      change 1 ≤ ∑ x ∈ closedBeaters T i, p x
      have h : ∃ j : Fin 2, hub j ∈ closedBeaters T i := by
        rcases i with i | j
        · exact ⟨i, by simp [closedBeaters, hub]⟩
        have hs := ht (leaf j)
        unfold IsSource at hs
        push Not at hs
        obtain ⟨a | a, ha⟩ := hs
        · exact ⟨a, by simpa [closedBeaters, hub, leaf] using ha⟩
        · simpa [K23, completeBipartiteGraph_adj, leaf] using Outcome.scheduled ha
      obtain ⟨j, hj⟩ := h
      exact single_le_sum (f := p) (fun i _ ↦ nn i) hj
    rw [← eq]
    apply le_trans (Hypergraph.weak hw hc)
    norm_num [Fintype.sum_sum_type, p]
  · have h : Sourceless (play 17) := by unfold Sourceless; decide +kernel
    have a : Mark (play 17) (hub 1) (leaf 0) := by unfold Mark; decide +kernel
    have b : Mark (play 17) (hub 0) (leaf 1) := by unfold Mark; decide +kernel
    obtain ⟨p, hp, le⟩ := ledger_cover h 3
    have arc (i j : Player) (hm : Mark (play 17) i j) : 1 ≤ p j + p i := by
      have ne := (Outcome.scheduled hm.1).ne'
      have hs : (closedBeaters (play 17) j).card ≤ 3 := by simp [hm.closed, ne]
      have e := hp.edge ⟨j, hs⟩
      change 1 ≤ ∑ x ∈ closedBeaters (play 17) j, p x at e
      rw [hm.closed] at e
      simpa [ne] using e
    rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three] at le
    linarith [arc _ _ a, arc _ _ b, hp.nonneg (leaf 2)]

end ScheduleCollusion
