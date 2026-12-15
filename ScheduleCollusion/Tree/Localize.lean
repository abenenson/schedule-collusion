module

public import ScheduleCollusion.Tree.Labels
public import ScheduleCollusion.Tree.Local
public import ScheduleCollusion.Tree.Sound

/-!
# Using a checked table on a subtree

Restrict the outcome to the labels of the table. A flip elsewhere
leaves this restriction fixed. The local rule and the optional second
measure therefore meet all the stability requirements of the joins.
-/

@[expose] public section

noncomputable section
namespace ScheduleCollusion.Tree

open Finset Function

variable {V W : Type*} {G : SimpleGraph V} {S : Finset V} {r : V} {a : Shape}

namespace Labels

variable [Fintype W] [Nonempty W] {H : SimpleGraph W} {f : W → V}

private def read (h : Labels H univ G S f) (T : Outcome G) : Outcome H where
  beats i j := T.beats (f i) (f j)
  asymm := T.asymm
  adj := (h.adj _ (mem_univ _) _ (mem_univ _)).trans T.adj

private def lift (h : Labels H univ G S f) (p : Outcome H → W → ℝ)
    (T : Outcome G) (i : V) : ℝ := p (read h T) (invFun f i)

private theorem value (h : Labels H univ G S f) (p : Outcome H → W → ℝ)
    (T : Outcome G) (i : W) : lift h p T (f i) = p (read h T) i := by
  unfold lift
  rw [leftInverse_invFun h.injective i]

private theorem total (h : Labels H univ G S f) (p : Outcome H → W → ℝ) (T : Outcome G) :
    ∑ i ∈ S, lift h p T i = ∑ x, p (read h T) x := by
  symm
  exact sum_bij (fun x _ ↦ f x) h.maps h.inj
    (fun b hb ↦ let ⟨i, hi, he⟩ := h.onto b hb; ⟨i, hi, he⟩) (fun x _ ↦ (value h p T x).symm)

private theorem stable (h : Labels H univ G S f) (p : Outcome H → W → ℝ)
    (hn : ∀ T i, 0 ≤ p T i)
    (hf : ∀ T U i j, Flip T U i j → p U i + p U j = p T i + p T j) :
    Stable G S (lift h p) := by
  refine ⟨fun T i _ ↦ hn _ _, ?_, ?_⟩
  · intro T U i j e hi hj
    obtain ⟨x, _, rfl⟩ := h.onto i hi
    obtain ⟨y, _, rfl⟩ := h.onto j hj
    have he : Flip (read h T) (read h U) x y :=
      ⟨e.1, e.2.1, fun a b hab hba ↦
        ⟨h.injective (e.2.2 _ _ hab hba).1, h.injective (e.2.2 _ _ hab hba).2⟩⟩
    simp only [value, hf _ _ _ _ he]
  · intro T U i j e hout
    have eq : read h T = read h U := by
      by_contra ne
      obtain ⟨x, y, a, b⟩ := exists_reversal ne
      obtain ⟨rfl, rfl⟩ := e.2.2 (f x) (f y) a b
      exact hout.elim (fun hn ↦ hn (h.maps _ (mem_univ _)))
        (fun hn ↦ hn (h.maps _ (mem_univ _)))
    funext a
    rw [lift, lift, eq]

theorem localize (h : Labels H univ G S f) (P : Rule H) (hs : SourceConsistent P)
    (hp : PairGain P 0) (w : W) :
    ZeroOn G S ∧ (Auxiliary P w → Joinable G S (f w)) := by
  have hv := stable h P.p P.nonneg (by
    intro T U i j he
    apply le_antisymm
    · simpa using hp.2 T U i j he
    simpa [add_comm] using hp.2 U T j i he.symm)
  have force {T : Outcome G} {i : V} (hi : UniqueOn T S i) : lift h P.p T i = 1 := by
    obtain ⟨x, _, rfl⟩ := h.onto i hi.1.1
    rw [value]
    apply hs
    refine ⟨fun y ↦ hi.1.2 _ (h.maps y (mem_univ _)), ?_⟩
    intro j hj
    apply h.injective
    apply hi.2
    refine ⟨h.maps j (mem_univ _), ?_⟩
    intro k hk
    obtain ⟨b, _, rfl⟩ := h.onto k hk
    exact hj b
  let Q : LocalRule G S :=
    ⟨lift h P.p, hv, fun T ↦ (total h P.p T).trans (P.sum_one _), force⟩
  refine ⟨⟨Q⟩, ?_⟩
  rintro ⟨p, hn, hz, ht, hf⟩
  refine ⟨Q, lift h p, stable h p hn hf, fun T ↦ (value h p T w).trans (hz _), ?_⟩
  intro T
  rw [total, ht]
  exact congrArg (1 - ·) (value h P.p T w).symm

end Labels

variable {t : Table}

theorem View.seed (h : View G S a) (ht : t.check = true) (hz : t.gain = 0)
    (hv : View t.graph univ a) : ZeroOn G S := by
  obtain ⟨_, hl, _⟩ := hv.choose_spec.labels h.choose_spec
  obtain ⟨P, hs, hp, _⟩ := t.sound ht
  simp only [hz, Nat.cast_zero, zero_div] at hp
  exact (hl.localize P hs hp 0).1

theorem Fits.seed (h : Fits G S r a) (ht : t.check = true) (hz : t.gain = 0)
    (hj : t.join = true) (hv : Fits t.graph univ 0 a) : Joinable G S r := by
  obtain ⟨f, hl, he⟩ := hv.labels h
  obtain ⟨P, hs, hp, hk⟩ := t.sound ht
  simp only [hz, Nat.cast_zero, zero_div] at hp
  rw [← he]
  exact (hl.localize P hs hp 0).2 (hk hj)

end ScheduleCollusion.Tree
end
