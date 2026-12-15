module

public import ScheduleCollusion.Tree.Sound
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Transport of pair guarantees

Graph isomorphisms relabel both outcomes and lotteries. They also
transport the extra measure for a rooted join.
-/

@[expose] public section

namespace ScheduleCollusion.Tree

open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Move an orientation along a schedule isomorphism. -/
def push (e : G ≃g H) (T : Outcome G) : Outcome H where
  beats i j := T.beats (e.symm i) (e.symm j)
  asymm := T.asymm
  adj := by
    exact e.symm.map_rel_iff.symm.trans T.adj

theorem push_source (e : G ≃g H) {T : Outcome G} {i : V} (h : UniqueSource T i) :
    UniqueSource (push e T) (e i) := by
  constructor
  · intro j
    simpa [push] using h.1 (e.symm j)
  · intro j hj
    have he : IsSource T (e.symm j) := by
      intro a
      simpa [push] using hj (e a)
    exact (e.apply_symm_apply j).symm.trans (congrArg e (h.2 _ he))

theorem push_flip (e : G ≃g H) {T U : Outcome G} {i j : V} (h : Flip T U i j) :
    Flip (push e T) (push e U) (e i) (e j) := by
  refine ⟨by simpa [push] using h.1, by simpa [push] using h.2.1, ?_⟩
  intro a b he hf
  obtain ⟨ha, hb⟩ := h.2.2 (e.symm a) (e.symm b) he hf
  simp [← ha, ← hb]

variable [Fintype V] [Fintype W]

/-- Pull a lottery back along an isomorphism. -/
def pull (e : G ≃g H) (r : Rule H) : Rule G where
  p T i := r.p (push e T) (e i)
  nonneg := fun T i ↦ r.nonneg _ _
  sum_one := by
    intro T
    exact (e.toEquiv.sum_comp (r.p (push e T))).trans (r.sum_one _)

theorem pull_bounds (e : G ≃g H) {r : Rule H} {a : ℝ}
    (hc : SourceConsistent r) (hg : PairGain r a) :
    SourceConsistent (pull e r) ∧ PairGain (pull e r) a := by
  exact ⟨fun T i h ↦ hc _ _ (push_source e h), hg.1,
    fun T U i j h ↦ hg.2 _ _ _ _ (push_flip e h)⟩

theorem pull_auxiliary (e : G ≃g H) {r : Rule H} {i : V}
    (h : Auxiliary r (e i)) : Auxiliary (pull e r) i := by
  obtain ⟨p, hn, hz, hs, hf⟩ := h
  refine ⟨fun T j ↦ p (push e T) (e j), fun T j ↦ hn _ _, fun T ↦ hz _, ?_, ?_⟩
  · intro T
    exact (e.toEquiv.sum_comp (p (push e T))).trans (hs _)
  · exact fun T U a b h ↦ hf _ _ _ _ (push_flip e h)

/-- Relabelling a schedule preserves the entire set of attainable pair bounds. -/
theorem bounds_congr (e : G ≃g H) : bounds G 2 = bounds H 2 := by
  ext a
  constructor
  · rintro ⟨r, hc, hg⟩
    obtain ⟨hc', hg'⟩ := pull_bounds e.symm hc ((pairGain_iff _ _).mpr hg)
    exact ⟨_, hc', (pairGain_iff _ _).mp hg'⟩
  · rintro ⟨r, hc, hg⟩
    obtain ⟨hc', hg'⟩ := pull_bounds e hc ((pairGain_iff _ _).mpr hg)
    exact ⟨_, hc', (pairGain_iff _ _).mp hg'⟩

end ScheduleCollusion.Tree
