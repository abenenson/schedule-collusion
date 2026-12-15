module

public import ScheduleCollusion.Example.Lower

/-!
# Two integer lotteries on the two-by-three schedule

Both numerator tables are indexed by the six labelled match results.
Each row is checked at every possible destination, including coalitions
with an uninvolved third player.
-/

@[expose] public section

namespace ScheduleCollusion.K23

open Finset

/-- Numerators in units of 1/6, five bits per player, hubs first. -/
def monotone : List ℕ :=
  [99, 192, 192, 192, 192, 192, 192, 192,
   6, 6144, 99, 6144, 99, 6144, 2164736, 6144,
   6, 99, 196608, 196608, 99, 2164736, 196608, 196608,
   6, 6144, 196608, 101376, 2164736, 6144, 196608, 2164736,
   6, 99, 99, 2164736, 6291456, 6291456, 6291456, 6291456,
   6, 6144, 2164736, 6144, 6291456, 3148800, 6291456, 2164736,
   6, 2164736, 196608, 196608, 6291456, 6291456, 3244032, 2164736,
   6, 6144, 196608, 2164736, 6291456, 2164736, 2164736, 2164736]

/-- Numerators in units of 1/22, five bits per player, hubs first. -/
def ordinary : List ℕ :=
  [363, 704, 704, 704, 704, 704, 704, 704,
   22, 22528, 363, 22528, 363, 22528, 2167046, 22528,
   22, 363, 720896, 720896, 363, 2230534, 720896, 720896,
   22, 22528, 720896, 2367554, 4262088, 22528, 720896, 2367554,
   22, 363, 363, 4262150, 23068672, 23068672, 23068672, 23068672,
   22, 22528, 2230472, 22528, 23068672, 8462402, 23068672, 8462402,
   22, 2166984, 720896, 720896, 23068672, 23068672, 8652866, 8652866,
   22, 22528, 720896, 2367554, 23068672, 8462402, 8652866, 2165000]

def pay (t : List ℕ) (u : Fin 64) (x : Player) : ℕ :=
  let i := Sum.elim (fun h : Fin 2 ↦ h.val) (fun j : Fin 3 ↦ j.val + 2) x
  ((t.getD u.val 0) >>> (5 * i)) % 32

/-- Exactly the players incident to a changed match. -/
def ends (u v : Fin 64) : Finset Player :=
  univ.filter fun x ↦ ∃ y, result u x y ≠ result v x y

def Safe (t : List ℕ) (a : ℕ) (u v : Fin 64) (S : Finset Player) : Prop :=
  ∑ i ∈ S, pay t v i ≤ (∑ i ∈ S, pay t u i) + a

instance (t : List ℕ) (a : ℕ) (u v : Fin 64) (S : Finset Player) : Decidable (Safe t a u v S) := by
  unfold Safe
  infer_instance

def Valid (t : List ℕ) (d a : ℕ) (m : Bool) (u : Fin 64) : Prop :=
  (∑ i, pay t u i = d) ∧
  (∀ i, UniqueSource (play u) i → pay t u i = d) ∧
  ∀ v : Fin 64, 2 ≤ (ends u v).card → (ends u v).card ≤ 3 →
    Safe t a u v (ends u v) ∧
    ((ends u v).card = 2 →
      (∀ x, Safe t a u v (insert x (ends u v))) ∧
      (m = true → ∀ i ∈ ends u v, ∀ j ∈ ends u v,
        Flip (play u) (play v) i j → pay t v i ≤ pay t u i))

instance (t : List ℕ) (d a : ℕ) (m : Bool) (u : Fin 64) : Decidable (Valid t d a m u) := by
  unfold Valid
  infer_instance

private def index (i j : Fin 8) : Fin 64 :=
  ⟨8 * i.val + j.val, by omega⟩

private def Both (u : Fin 64) := Valid monotone 6 4 true u ∧ Valid ordinary 22 12 false u

private instance (u : Fin 64) : Decidable (Both u) := by
  unfold Both
  infer_instance

private theorem batch0 : ∀ j, Both (index 0 j) := by
  decide +kernel

private theorem batch1 : ∀ j, Both (index 1 j) := by
  decide +kernel

private theorem batch2 : ∀ j, Both (index 2 j) := by
  decide +kernel

private theorem batch3 : ∀ j, Both (index 3 j) := by
  decide +kernel

private theorem batch4 : ∀ j, Both (index 4 j) := by
  decide +kernel

private theorem batch5 : ∀ j, Both (index 5 j) := by
  decide +kernel

private theorem batch6 : ∀ j, Both (index 6 j) := by
  decide +kernel

private theorem batch7 : ∀ j, Both (index 7 j) := by
  decide +kernel

/-- Both tables pass the tests at every labelled orientation. -/
theorem checked (u : Fin 64) : Valid monotone 6 4 true u ∧ Valid ordinary 22 12 false u := by
  have hi : ∃ i j, index i j = u := by
    refine ⟨⟨u.val / 8, by omega⟩, ⟨u.val % 8, by omega⟩, Fin.ext ?_⟩
    simp only [index]
    omega
  obtain ⟨i, j, rfl⟩ := hi
  fin_cases i
  · exact batch0 j
  · exact batch1 j
  · exact batch2 j
  · exact batch3 j
  · exact batch4 j
  · exact batch5 j
  · exact batch6 j
  · exact batch7 j

end ScheduleCollusion.K23
