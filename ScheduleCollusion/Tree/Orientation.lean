module

public import ScheduleCollusion.Tree.Words
public import ScheduleCollusion.Marks

/-!
# Reading orientations and reversing matches in a parent array

The larger endpoint identifies the match. The representation is a bijection
and toggling a bit is exactly a single reversal.
-/

@[expose] public section

namespace ScheduleCollusion.Tree.Table

variable {t : Table} (h : t.header = true)

/-- Winner at position j. -/
def won (u : t.Word) (j : t.Match) := if u.val.testBit j.val then child j else up h j

/-- Loser at position j. -/
def lost (u : t.Word) (j : t.Match) := if u.val.testBit j.val then up h j else child j

theorem lost_val (u : t.Word) (j : t.Match) : (lost h u j).val = t.loser u.val j.val := by
  unfold lost loser
  split <;> rfl

theorem match_index (u : t.Word) (j : t.Match) :
    max (won h u j).val (lost h u j).val = j.val + 1 := by
  have le : (up h j).val ≤ (child j).val := (up_lt h j).le
  unfold won lost
  split
  · exact max_eq_left le
  · exact max_eq_right le

theorem match_adj (u : t.Word) (j : t.Match) : t.graph.Adj (won h u j) (lost h u j) := by
  rw [endpoints h]
  refine ⟨j, ?_⟩
  unfold won lost
  split <;> simp

/-- An outcome with exactly the winners recorded by u. -/
def play (u : t.Word) : Outcome t.graph where
  beats x y := ∃ j, x = won h u j ∧ y = lost h u j
  asymm := by
    rintro x y ⟨j, rfl, rfl⟩ ⟨k, ha, hb⟩
    have eq := match_index h u j
    rw [ha, hb, max_comm, match_index] at eq
    obtain rfl := Fin.ext (Nat.succ.inj eq)
    exact (match_adj h u k).ne hb
  adj := by
    intro x y
    constructor
    · intro e
      obtain ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (endpoints h).mp e
      · by_cases b : u.val.testBit j.val = true
        · exact .inr ⟨j, by simp [won, lost, b]⟩
        · exact .inl ⟨j, by simp [won, lost, b]⟩
      · by_cases b : u.val.testBit j.val = true
        · exact .inl ⟨j, by simp [won, lost, b]⟩
        · exact .inr ⟨j, by simp [won, lost, b]⟩
    · rintro (⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩)
      · exact match_adj h u j
      · exact (match_adj h u j).symm

theorem match_result (u : t.Word) (j : t.Match) :
    (play h u).beats (won h u j) (lost h u j) := by
  exact ⟨j, rfl, rfl⟩

theorem read_bit (u : t.Word) (j : t.Match) :
    (play h u).beats (child j) (up h j) ↔ u.val.testBit j.val = true := by
  have e := match_result h u j
  unfold won lost at e
  split at e
  · exact iff_of_true e ‹_›
  · exact iff_of_false ((play h u).asymm e) ‹_›

theorem represented (T : Outcome t.graph) : ∃ u, play h u = T := by
  classical
  let f := fun j ↦ decide (T.beats (child j) (up h j))
  let u := t.bits.symm f
  have he (j : t.Match) : u.val.testBit j.val = f j := congrFun (t.bits.apply_symm_apply f) j
  have sub (x y : t.Vertex) (e : (play h u).beats x y) : T.beats x y := by
    obtain ⟨j, rfl, rfl⟩ := e
    have adj : t.graph.Adj (up h j) (child j) := (endpoints h).mpr ⟨j, .inl ⟨rfl, rfl⟩⟩
    by_cases b : T.beats (child j) (up h j)
    · simp [won, lost, he, f, b]
    · simpa [won, lost, he, f, b] using (T.adj.mp adj).resolve_right b
  refine ⟨u, Outcome.ext ?_⟩
  funext x y
  exact propext ⟨sub x y, fun e ↦ ((play h u).adj.mp (Outcome.scheduled e)).resolve_right
    fun r ↦ T.asymm e (sub _ _ r)⟩

theorem play_injective : Function.Injective (play h) := by
  intro u v eq
  apply t.bits.injective
  funext j
  change u.val.testBit j.val = v.val.testBit j.val
  rw [Bool.eq_iff_iff, ← read_bit h, ← read_bit h, eq]

theorem flip_match (u : t.Word) (j : t.Match) :
    Flip (play h u) (play h (toggle j u)) (won h u j) (lost h u j) := by
  refine ⟨match_result h u j, ?_, ?_⟩
  · have e := match_result h (toggle j u) j
    cases hb : u.val.testBit j.val <;> simpa [won, lost, toggle_bit, hb] using e
  · rintro x y ⟨k, rfl, rfl⟩ e
    by_cases eq : j = k
    · subst k
      exact ⟨rfl, rfl⟩
    have e' := match_result h (toggle j u) k
    rw [won, lost, toggle_keep eq] at e'
    exact ((play h (toggle j u)).asymm e' e).elim

theorem flip_word {u v : t.Word} {x y : t.Vertex} (hf : Flip (play h u) (play h v) x y) :
    ∃ j, x = won h u j ∧ y = lost h u j ∧ v = toggle j u := by
  obtain ⟨j, rfl, rfl⟩ := hf.1
  refine ⟨j, rfl, rfl, play_injective h ?_⟩
  have ht := flip_match h u j
  by_contra ne
  obtain ⟨a, b, e, f⟩ := exists_reversal ne
  rcases (play h u).adj.mp (Outcome.scheduled e) with k | k
  · obtain ⟨rfl, rfl⟩ := ht.2.2 _ _ k f
    exact (play h v).asymm e hf.2.1
  · obtain ⟨rfl, rfl⟩ := hf.2.2 _ _ k e
    exact (play h (toggle j u)).asymm f ht.2.1

end ScheduleCollusion.Tree.Table
