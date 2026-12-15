module

public import ScheduleCollusion.Tree.Centroid
public import ScheduleCollusion.Tree.Drawings
public import ScheduleCollusion.Tree.Menu

/-!
# Fringe restrictions in a minimal counterexample

The inductive orders are two, four and all orders at least six. A single
edge cannot separate two such orders in a minimal counterexample. In
particular, except at order seven, a large counterexample cannot contain
a pendant two-vertex subtree at any depth.
-/

@[expose] public section

namespace ScheduleCollusion.Tree

open Shape Twig

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {a b : Shape} {xs : List Shape}

/-- Orders at which every tree admits a zero rule by the induction. -/
def Easy (n : ℕ) : Prop := n = 2 ∨ n = 4 ∨ 6 ≤ n

/-- Induction hypothesis on the smaller induced subtrees. -/
def Smaller (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ {A a}, View G A a → Easy a.size → a.size < n → ZeroOn G A

/-- A putative failure with the induction hypothesis available. -/
structure Obstacle (G : SimpleGraph V) (S : Finset V) : Prop where
  forest : G.IsAcyclic
  ih : Smaller G S.card
  fails : ¬ ZeroOn G S

theorem Obstacle.no_cut (h : Obstacle G S) (hf : Fringe G S b) (hb : Easy b.size)
    (ha : Easy (S.card - b.size)) : False := by
  obtain ⟨a, hv⟩ := hf
  have he := hv.card
  rw [size] at he
  rw [he, Nat.add_sub_cancel] at ha
  have ap := a.positive
  have bp := b.positive
  apply h.fails
  refine hv.by_bridge h.forest ?_ ?_ (fun _ hh ↦ h.ih hh ha (by omega))
    (fun _ hh ↦ h.ih hh hb (by omega))
  · unfold Easy at ha
    omega
  unfold Easy at hb
  omega

theorem Obstacle.small (h : Obstacle G S) (hf : Fringe G S b) (hb : 2 * b.size ≤ S.card) :
    b.size ≤ 5 := by
  by_contra! h6
  exact h.no_cut hf (.inr (.inr h6)) (.inr (.inr (by omega)))

theorem Obstacle.no_two (h : Obstacle G S) (hf : Fringe G S b) (hn : 6 ≤ S.card)
    (h7 : S.card ≠ 7) : b.size ≠ 2 := by
  intro he
  apply h.no_cut hf (.inl he)
  unfold Easy
  omega

private def short := [L, E, C, D]

private theorem short_mem (ha : a.size ≤ 3) : a ∈ short := by
  have step : ∀ a ∈ short, ∀ b ∈ short, (add a b).size ≤ 3 → add a b ∈ short := by
    decide +kernel
  induction a with
  | tip => exact List.mem_cons_self
  | add a b ia ib =>
    rw [size] at ha
    exact step _ (ia (by omega)) _ (ib (by omega)) ha

private def thin := [L, E, C, T, U, Q, F, rose [C, L]]

private theorem thin_mem {xs : List Shape} (h : Obstacle G S) (hn : 6 ≤ S.card) (h7 : S.card ≠ 7)
    (ha : (rose xs).size ≤ 5) (hb : 2 * (rose xs).size ≤ S.card)
    (hh : ∀ b ∈ xs, Fringe G S b) : rose xs ∈ thin := by
  cases xs with
  | nil => exact List.mem_cons_self
  | cons b xs =>
    have step : ∀ a ∈ thin, ∀ b ∈ thin, b.size ≠ 2 → b.size ≠ 4 → (add a b).size ≤ 5 →
        add a b ∈ thin := by decide +kernel
    obtain ⟨ys, rfl⟩ := b.children
    have hf := hh (rose ys) (by simp)
    have hp := (rose xs).positive
    have hq := (rose ys).positive
    rw [rose, size] at ha hb
    have hx := thin_mem h hn h7 (xs := xs) (by omega) (by omega)
      (fun a ha ↦ hh a (List.mem_cons_of_mem _ ha))
    have hy := thin_mem h hn h7 (xs := ys) (by omega) (by omega) (fun _ ha ↦ hf.child ha)
    refine step _ hx _ hy (h.no_two hf hn h7) ?_ ha
    intro e
    exact h.no_cut hf (.inr (.inl e)) (.inr (.inr (by omega)))
termination_by (rose xs).size
decreasing_by
  all_goals subst_vars; rw [rose, size]; omega

/-- Order the two children of the five-vertex fork branch consistently. -/
def orderFork (b : Shape) := if b = rose [C, L] then F else b

theorem ordered (h : View G S (rose xs)) : View G S (rose (xs.map orderFork)) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, ?_⟩
  induction xs generalizing S with
  | nil => exact hr
  | cons b xs ih =>
    rw [rose] at hr
    cases hr with
    | grow k ha hb =>
      refine .grow k (ih ha) ?_
      unfold orderFork
      split
      · subst b
        exact hb.swap
      exact hb

theorem orderFork_size (b : Shape) : (orderFork b).size = b.size := by
  unfold orderFork
  split
  · subst b
    rfl
  rfl

theorem orderFork_ne (b : Shape) : orderFork b ≠ rose [C, L] := by
  unfold orderFork
  split
  · decide +kernel
  assumption

/-- Small branches are covered by the short or thin lists. -/
theorem Obstacle.branch (h : Obstacle G S) (hf : Fringe G S b)
    (hb : 2 * b.size ≤ S.card) (ho : b ≠ rose [C, L]) :
    (b = L) ∨ (b = E ∧ (S.card = 4 ∨ S.card = 5 ∨ S.card = 7)) ∨
    (b = C ∧ 6 ≤ S.card) ∨ (b = D ∧ S.card = 7) ∨
    ((b = T ∨ b = U) ∧ S.card = 9) ∨ ((b = Q ∨ b = F) ∧ 10 ≤ S.card) := by
  by_cases hs : S.card ≤ 5 ∨ S.card = 7
  · have hm := short_mem (a := b) (by omega)
    simp only [short, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · change 2 * 2 ≤ _ at hb
      exact .inr (.inl ⟨rfl, by omega⟩)
    · change 2 * 3 ≤ _ at hb
      exact .inr (.inr (.inl ⟨rfl, by omega⟩))
    · change 2 * 3 ≤ _ at hb
      exact .inr (.inr (.inr (.inl ⟨rfl, by omega⟩)))
  have hn : 6 ≤ S.card := by omega
  have h7 : S.card ≠ 7 := by omega
  have hm : b ∈ thin := by
    obtain ⟨ys, rfl⟩ := b.children
    exact thin_mem h hn h7 (h.small hf hb) hb (fun _ h ↦ hf.child h)
  have h4 (he : b.size = 4) : S.card = 9 := by
    by_contra h9
    exact h.no_cut hf (.inr (.inl he)) (by unfold Easy; omega)
  simp only [thin, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | eq
  · exact .inl rfl
  · exact (h.no_two hf hn h7 rfl).elim
  · exact .inr (.inr (.inl ⟨rfl, hn⟩))
  · exact .inr (.inr (.inr (.inr (.inl ⟨.inl rfl, h4 rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inl ⟨.inr rfl, h4 rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨.inl rfl, hb⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨.inr rfl, hb⟩))))
  exact (ho eq).elim

end ScheduleCollusion.Tree
