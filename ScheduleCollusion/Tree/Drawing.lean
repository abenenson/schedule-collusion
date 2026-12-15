module

public import ScheduleCollusion.Tree.Localize

/-!
# Checking the shape of a seed

A drawing names the vertices in a particular rooted view. At each step
we test disjointness and all crossing edges. Verification yields a proof
of the shape required by the local rule construction.
-/

@[expose] public section

namespace ScheduleCollusion.Tree

open Finset Shape

/-- A labelled version of a rooted shape. -/
inductive Drawing (V : Type*)
  | leaf (x : V)
  | link (a b : Drawing V)

namespace Drawing

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def root : Drawing V → V
  | leaf x => x
  | link a _ => root a

def verts : Drawing V → Finset V
  | leaf x => {x}
  | link a b => verts a ∪ verts b

def shape : Drawing V → Shape
  | leaf _ => tip
  | link a b => add (shape a) (shape b)

/-- Test every cut in the drawing. -/
def valid (G : SimpleGraph V) [DecidableRel G.Adj] : Drawing V → Bool
  | leaf _ => true
  | link a b => valid G a && valid G b && decide (Disjoint a.verts b.verts) &&
    decide (G.Adj a.root b.root) &&
    decide (∀ i ∈ a.verts, ∀ j ∈ b.verts, G.Adj i j → i = a.root ∧ j = b.root)

theorem fits (d : Drawing V) (h : valid G d = true) : Fits G d.verts d.root d.shape := by
  induction d with
  | leaf x => exact .tip x
  | link a b ia ib =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, he⟩, hc⟩ := h
    refine .grow ⟨?_, hd, (ia ha).root, (ib hb).root, he, hc⟩ (ia ha) (ib hb)
    ext i
    simp [verts]

theorem full [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : Drawing V)
    (h : valid G d = true ∧ d.verts = univ) : Fits G univ d.root d.shape := by
  rw [← h.2]
  exact fits d h.1

end Drawing

namespace Twig

/-- A leaf. -/
abbrev L := tip
/-- A single edge. -/
abbrev E := rose [L]
/-- Three vertices rooted at the centre. -/
abbrev C := rose [L, L]
/-- Three vertices rooted at an end. -/
abbrev D := rose [E]
/-- Four vertices rooted at the centre of the star. -/
abbrev T := rose [L, L, L]
/-- Four vertices rooted at a leaf of the star. -/
abbrev U := rose [C]
/-- Five vertices rooted at the centre of the star. -/
abbrev Q := rose [L, L, L, L]
/-- Five vertices with branches L and C. -/
abbrev F := rose [L, C]

end Twig
end ScheduleCollusion.Tree
