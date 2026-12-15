module

public import ScheduleCollusion.Tree.Prune

/-!
# Small orders

After the fringe reduction we need only the branch multisets listed
below. Each list equality is checked in the kernel. The cases are solved
by a seed, a cut to the five-vertex star, or a join to a smaller tree.
-/

public section

namespace ScheduleCollusion.Tree

open Shape Twig

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {a : Shape}
  {xs : List Shape}

theorem Obstacle.menu (h : Obstacle G S) (hv : View G S a) (n : ℕ) (hn : S.card = n) :
    ∃ ys ∈ menus (catalogue n) (n - 1), View G S (rose ys) := by
  obtain ⟨xs, hx, hl⟩ := h.reduced hv
  obtain ⟨ys, hm, p⟩ := menus_complete hl
  have hw := hx.card
  rw [rose_size] at hw
  rw [hn, show weight xs = n - 1 by omega] at hm
  exact ⟨ys, hm, hx.perm p⟩

private theorem leaves (h : Obstacle G S) (hv : View G S (rose (L :: L :: L :: xs)))
    (he : Easy (S.card - 3)) : False := by
  exact h.no_join (xs := [L, L, L]) (ys := xs) hv (by decide) he
    (fun _ _ v ↦ join_leaves v)

private theorem fork_join (h : Obstacle G S) (hv : View G S (rose (L :: rose xs :: [C])))
    (he : Easy (S.card - 5)) : False := by
  have v : View G S (rose (F :: xs)) := hv.swap.rotate
  exact h.no_join (xs := [F]) (ys := xs) v (by decide) he (fun _ _ w ↦ join_fork w)

private theorem star_cut (h : Obstacle G S) (hv : View G S (rose [T, a])) (ha : a.size = 4) :
    False := by
  have v : View G S (add (rose [T]) a) := hv.swap
  have hc := v.card
  rw [size, ha] at hc
  change S.card = 5 + 4 at hc
  refine h.fails (v.by_bridge h.forest (by decide) (by omega) ?_ ?_)
  · exact fun _ w ↦ zero_star5 w.rotate
  exact fun _ w ↦ h.ih w (.inr (.inl ha)) (by omega)

private theorem order2 (h : Obstacle G S) (hv : View G S a) (hn : S.card = 2) : False := by
  have eq : menus (catalogue 2) 1 =
      [[L]] := by
    decide +kernel
  obtain ⟨ys, hm, hy⟩ := h.menu hv _ hn
  change ys ∈ menus (catalogue 2) 1 at hm
  rw [eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst ys
  exact h.fails (hy.seed edge_checked rfl ⟨_, edge_view⟩)

private theorem order4 (h : Obstacle G S) (hv : View G S a) (hn : S.card = 4) : False := by
  have eq : menus (catalogue 4) 3 =
      [[L, E], [L, L, L]] := by
    decide +kernel
  obtain ⟨ys, hm, hy⟩ := h.menu hv _ hn
  change ys ∈ menus (catalogue 4) 3 at hm
  rw [eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact h.fails (hy.seed path4_checked rfl ⟨_, path4_view⟩)
  · exact h.fails (hy.seed join0_checked rfl ⟨_, join0_view⟩)

private theorem order6 (h : Obstacle G S) (hv : View G S a) (hn : S.card = 6) : False := by
  have eq : menus (catalogue 6) 5 =
      [[L, L, C], [L, L, L, L, L]] := by
    decide +kernel
  obtain ⟨ys, hm, hy⟩ := h.menu hv _ hn
  change ys ∈ menus (catalogue 6) 5 at hm
  rw [eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact h.fails (hy.seed join3_checked rfl ⟨_, join3_view⟩)
  · exact h.fails (hy.seed tree6_0_checked rfl ⟨_, tree6_0_view⟩)

private theorem order7 (h : Obstacle G S) (hv : View G S a) (hn : S.card = 7) : False := by
  have eq : menus (catalogue 7) 6 =
      [[D, D], [C, D], [C, C], [E, E, E], [L, E, D], [L, E, C], [L, L, E, E], [L, L, L, D],
       [L, L, L, C], [L, L, L, L, E], [L, L, L, L, L, L]] := by
    decide +kernel
  obtain ⟨ys, hm, hy⟩ := h.menu hv _ hn
  change ys ∈ menus (catalogue 7) 6 at hm
  rw [eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.fails (hy.seed tree7_10_checked rfl ⟨_, tree7_10_view⟩)
  · exact h.fails (hy.seed tree7_7_checked rfl ⟨_, tree7_7_view⟩)
  · exact h.fails (hy.seed join2_checked rfl ⟨_, join2_view⟩)
  · exact h.fails (hy.seed tree7_9_checked rfl ⟨_, tree7_9_view⟩)
  · exact h.fails (hy.seed tree7_8_checked rfl ⟨_, tree7_8_view⟩)
  · exact fork_join (xs := [L]) h hy (by unfold Easy; omega)
  · exact h.fails (hy.seed tree7_4_checked rfl ⟨_, tree7_4_view⟩)
  · exact leaves h hy (by unfold Easy; omega)
  · exact leaves h hy (by unfold Easy; omega)
  · exact leaves h hy (by unfold Easy; omega)
  · exact leaves h hy (by unfold Easy; omega)

private theorem order8 (h : Obstacle G S) (hv : View G S a) (hn : S.card = 8) : False := by
  have eq : menus (catalogue 8) 7 =
      [[L, C, C], [L, L, L, L, C], [L, L, L, L, L, L, L]] := by
    decide +kernel
  obtain ⟨ys, hm, hy⟩ := h.menu hv _ hn
  change ys ∈ menus (catalogue 8) 7 at hm
  rw [eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · have p : [L, C, C].Perm [C, C, L] :=
      (List.Perm.swap C L [C]).trans ((List.Perm.swap C L []).cons C)
    exact h.no_join (xs := [C, C]) (ys := [L]) (hy.perm p) (by decide)
      (by change Easy (S.card - 6); unfold Easy; omega) (fun _ _ v ↦ join_cherries v)
  · exact h.fails (hy.seed tree8_2_checked rfl ⟨_, tree8_2_view⟩)
  · exact h.fails (hy.by_join (xs := [L, L, L]) (ys := [L, L, L, L]) h.forest
      (fun _ _ v ↦ join_leaves v) (fun _ v ↦ zero_star5 v))

private theorem order9 (h : Obstacle G S) (hv : View G S a) (hn : S.card = 9) : False := by
  have eq : menus (catalogue 9) 8 =
      [[U, U], [T, U], [T, T], [L, C, U], [L, C, T], [L, L, C, C], [L, L, L, L, U],
       [L, L, L, L, T], [L, L, L, L, L, C], [L, L, L, L, L, L, L, L]] := by
    decide +kernel
  obtain ⟨ys, hm, hy⟩ := h.menu hv _ hn
  change ys ∈ menus (catalogue 9) 8 at hm
  rw [eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.fails (hy.seed tree9_35_checked rfl ⟨_, tree9_35_view⟩)
  · exact star_cut h hy rfl
  · exact star_cut h hy rfl
  · exact fork_join (xs := [C]) h
      (hy.perm ((List.Perm.swap U C []).cons L)) (by unfold Easy; omega)
  · exact fork_join (xs := [L, L, L]) h
      (hy.perm ((List.Perm.swap T C []).cons L)) (by unfold Easy; omega)
  · exact h.no_join (xs := [L, L, C]) (ys := [C]) hy (by decide)
      (by change Easy (S.card - 5); unfold Easy; omega) (fun _ _ v ↦ join_mixed v)
  · exact leaves h hy (by unfold Easy; omega)
  · exact leaves h hy (by unfold Easy; omega)
  · exact leaves h hy (by unfold Easy; omega)
  · exact leaves h hy (by unfold Easy; omega)

private theorem order10 (h : Obstacle G S) (hv : View G S a) (hn : S.card = 10) : False := by
  have eq : menus (catalogue 10) 9 =
      [[C, C, C], [L, C, F], [L, C, Q], [L, L, L, C, C], [L, L, L, L, F], [L, L, L, L, Q],
       [L, L, L, L, L, L, C], [L, L, L, L, L, L, L, L, L]] := by
    decide +kernel
  obtain ⟨ys, hm, hy⟩ := h.menu hv _ hn
  change ys ∈ menus (catalogue 10) 9 at hm
  rw [eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.no_join (xs := [C, C]) (ys := [C]) hy (by decide)
      (by change Easy (S.card - 6); unfold Easy; omega) (fun _ _ v ↦ join_cherries v)
  · exact h.fails (hy.seed tree10_60_checked rfl ⟨_, tree10_60_view⟩)
  · have v : View G S (rose [F, L, L, L, L]) :=
      (hy.perm ((List.Perm.swap Q C []).cons L)).swap.rotate
    exact h.fails (v.by_join (xs := [F]) (ys := [L, L, L, L]) h.forest
      (fun _ _ w ↦ join_fork w) (fun _ w ↦ zero_star5 w))
  · exact leaves h hy (by unfold Easy; omega)
  · exact leaves h hy (by unfold Easy; omega)
  · exact leaves h hy (by unfold Easy; omega)
  · exact leaves h hy (by unfold Easy; omega)
  · exact leaves h hy (by unfold Easy; omega)

private theorem order11 (h : Obstacle G S) (hv : View G S a) (hn : S.card = 11) : False := by
  have eq : menus (catalogue 11) 10 =
      [[L, C, C, C], [L, L, L, L, C, C], [L, L, L, L, L, L, L, C],
       [L, L, L, L, L, L, L, L, L, L]] := by
    decide +kernel
  obtain ⟨ys, hm, hy⟩ := h.menu hv _ hn
  change ys ∈ menus (catalogue 11) 10 at hm
  rw [eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact h.fails (hy.seed tree11_140_checked rfl ⟨_, tree11_140_view⟩)
  · exact leaves h hy (by unfold Easy; omega)
  · exact leaves h hy (by unfold Easy; omega)
  · exact leaves h hy (by unfold Easy; omega)

/-- The induction yields a zero rule on every tree of an eligible order. -/
theorem zero_of_easy (ht : G.IsAcyclic) (hv : View G S a) (he : Easy S.card) :
    ZeroOn G S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S a with
  | ind n ih =>
    by_contra bad
    have ho : Obstacle G S := by
      refine ⟨ht, ?_, bad⟩
      intro A b hb hbe hlt
      apply ih A.card (by rw [hb.card, ← hn]; exact hlt) hb _ rfl
      rwa [hb.card]
    obtain ⟨xs, hx, hl⟩ := ho.reduced hv
    have hb := ho.bounded hx hl
    have hc : S.card = 2 ∨ S.card = 4 ∨ S.card = 6 ∨ S.card = 7 ∨
        S.card = 8 ∨ S.card = 9 ∨ S.card = 10 ∨ S.card = 11 := by
      unfold Easy at he
      omega
    rcases hc with h | h | h | h | h | h | h | h
    · exact order2 ho hv h
    · exact order4 ho hv h
    · exact order6 ho hv h
    · exact order7 ho hv h
    · exact order8 ho hv h
    · exact order9 ho hv h
    · exact order10 ho hv h
    exact order11 ho hv h

end ScheduleCollusion.Tree
