module

public import ScheduleCollusion.Tree.Transport

/-!
# Relabelling coalitions of arbitrary size
-/

@[expose] public section

namespace ScheduleCollusion

open SimpleGraph Finset ScheduleCollusion.Tree

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {r : Rule H} {k : ℕ} {a : ℝ}

private theorem pull_gain (e : G ≃g H) (h : Gain r k a) : Gain (pull e r) k a := by
  intro T U S hs hi
  have m : Internal (push e T) (push e U) (S.map e.toEquiv.toEmbedding) := by
    intro i j h₁ h₂
    obtain ⟨x, y⟩ := hi (e.symm i) (e.symm j) h₁ h₂
    exact ⟨mem_map.mpr ⟨_, x, e.apply_symm_apply i⟩, mem_map.mpr ⟨_, y, e.apply_symm_apply j⟩⟩
  have z := h _ _ _ (by simpa using hs) m
  rw [sum_map, sum_map] at z
  exact z

private theorem transfer (e : G ≃g H) : bounds H k ⊆ bounds G k := by
  rintro _ ⟨q, hc, hg⟩
  exact ⟨pull e q, fun _ _ h ↦ hc _ _ (push_source e h), pull_gain e hg⟩

private theorem transfer_mono (e : G ≃g H) : monotoneBounds H k ⊆ monotoneBounds G k := by
  rintro _ ⟨q, hc, hm, hg⟩
  exact ⟨pull e q, fun _ _ h ↦ hc _ _ (push_source e h),
    fun _ _ _ _ h ↦ hm _ _ _ _ (push_flip e h), pull_gain e hg⟩

/-- Relabelling the players preserves all attainable coalition bounds. -/
theorem bounds_congr (e : G ≃g H) (k : ℕ) : bounds G k = bounds H k := by
  exact Set.Subset.antisymm (transfer e.symm) (transfer e)

/-- The same transport preserves monotonicity. -/
theorem monotoneBounds_congr (e : G ≃g H) (k : ℕ) :
    monotoneBounds G k = monotoneBounds H k := by
  exact Set.Subset.antisymm (transfer_mono e.symm) (transfer_mono e)

end ScheduleCollusion
