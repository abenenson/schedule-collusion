module

public import ScheduleCollusion.Tree.Fringe

/-!
# The large-order reduction

A branch of order five is either a star, removable across its incoming
edge, or a fork that can be joined to the remainder at the root. Only
leaves and three-vertex stars survive from order eleven onwards. Three
leaves or two such stars suffice for a join from order twelve onwards.
-/

@[expose] public section

namespace ScheduleCollusion.Tree

open Shape Twig

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {r : V}
  {a : Shape} {xs ys : List Shape}

theorem join_leaves (h : Fits G S r (rose [L, L, L])) : Joinable G S r := by
  exact h.seed join0_checked rfl rfl join0_view

theorem join_fork (h : Fits G S r (rose [F])) : Joinable G S r := by
  exact h.seed join1_checked rfl rfl join1_view

theorem join_cherries (h : Fits G S r (rose [C, C])) : Joinable G S r := by
  exact h.seed join2_checked rfl rfl join2_view

theorem join_mixed (h : Fits G S r (rose [L, L, C])) : Joinable G S r := by
  exact h.seed join3_checked rfl rfl join3_view

theorem zero_star5 (h : View G S Q) : ZeroOn G S := by
  exact h.seed star5_checked rfl ⟨_, star5_view⟩

theorem Obstacle.no_join (h : Obstacle G S) (hv : View G S (rose (xs ++ ys)))
    (hp : 0 < weight xs) (he : Easy (S.card - weight xs))
    (hj : ∀ A r, Fits G A r (rose xs) → Joinable G A r) : False := by
  have eq : S.card = (rose ys).size + weight xs := by
    rw [hv.card, rose_size, rose_size]
    simp only [weight, List.map_append, List.sum_append]
    omega
  rw [eq, Nat.add_sub_cancel] at he
  exact h.fails (hv.by_join h.forest hj (fun _ v ↦ h.ih v he (by omega)))

private theorem no_five (h : Obstacle G S) (hv : View G S (rose xs))
    (hn : 11 ≤ S.card) (ha : a ∈ xs) (he : a = Q ∨ a = F) : False := by
  have hv' := hv.perm (List.perm_cons_erase ha)
  rcases he with rfl | rfl
  · rw [rose] at hv'
    have hc := hv'.card
    rw [size] at hc
    change S.card = _ + 5 at hc
    exact h.fails (hv'.by_bridge h.forest (by omega) (by decide)
      (fun _ v ↦ h.ih v (.inr (.inr (by omega))) (by omega)) (fun _ v ↦ zero_star5 v))
  exact h.no_join (xs := [F]) (ys := xs.erase F) hv' (by decide)
    (.inr (.inr (by change 6 ≤ S.card - 5; omega))) (fun _ _ v ↦ join_fork v)

private theorem listed (h : Obstacle G S) (hv : View G S (rose xs))
    (ha : a ∈ xs) (hb : 2 * a.size ≤ S.card) (ho : a ≠ rose [C, L]) :
    a ∈ catalogue S.card := by
  rcases h.branch (hv.fringe ha) hb ho with rfl | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ |
      ⟨he, hn⟩ | ⟨he, hn⟩
  · unfold catalogue
    split_ifs <;> simp
  · rcases hn with h | h | h <;> rw [h] <;> decide
  · unfold catalogue
    split_ifs <;> first | omega | simp
  · rw [hn]
    decide
  · rw [hn]
    rcases he with rfl | rfl <;> decide
  · by_cases hl : 11 ≤ S.card
    · exact (no_five h hv hl ha he).elim
    rw [show S.card = 10 by omega]
    rcases he with rfl | rfl <;> decide

theorem Obstacle.reduced (h : Obstacle G S) (hv : View G S a) :
    ∃ xs, View G S (rose xs) ∧ ∀ b ∈ xs, b ∈ catalogue S.card := by
  obtain ⟨xs, hr, hb⟩ := centroid hv
  refine ⟨_, ordered hr, ?_⟩
  intro b hmem
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmem
  exact listed h (ordered hr) hmem (by rw [orderFork_size]; exact hb c hc) (orderFork_ne c)

theorem Obstacle.bounded (h : Obstacle G S) (hv : View G S (rose xs))
    (hl : ∀ b ∈ xs, b ∈ catalogue S.card) : S.card ≤ 11 := by
  by_contra! hn
  have hc : catalogue S.card = [L, C] := by
    unfold catalogue
    split_ifs <;> first | omega | rfl
  rw [hc] at hl
  obtain ⟨k, ys, p, hy⟩ := peel hl
  have hk : k < 3 := by
    by_contra! hk
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [List.replicate_add, List.append_assoc] at p
    exact h.no_join (xs := [L, L, L]) (ys := List.replicate i L ++ ys)
      (hv.perm p) (by decide) (.inr (.inr (by change 6 ≤ S.card - 3; omega)))
      (fun _ _ v ↦ join_leaves v)
  obtain ⟨m, zs, q, hz⟩ := peel hy
  have hm : m < 2 := by
    by_contra! hm
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [List.replicate_add, List.append_assoc] at q
    have ep := (p.trans List.perm_append_comm).trans (q.append_right _)
    rw [List.append_assoc] at ep
    exact h.no_join (xs := [C, C]) (ys := (List.replicate i C ++ zs) ++ List.replicate k L)
      (hv.perm ep) (by decide) (.inr (.inr (by change 6 ≤ S.card - 6; omega)))
      (fun _ _ v ↦ join_cherries v)
  have hnil : zs = [] := List.eq_nil_iff_forall_not_mem.mpr fun _ ha ↦
    List.not_mem_nil (hz _ ha)
  have he := hv.card
  rw [rose_size, weight_perm p, weight_block, weight_perm q, weight_block, hnil] at he
  change S.card = 1 + (k * 1 + (m * 3 + 0)) at he
  omega

end ScheduleCollusion.Tree
