module

/-!
# Integer witnesses for rooted trees

`Table.check` inspects every result vector and every single-edge reversal. A set bit j
means child j+1 beats its parent. Each row packs the vertex numerators from low to high
bits, followed by the auxiliary measure in a join witness. Rows are grouped in lists
of 32 for lookup and checked in separate blocks.

`Table.checkDual` evaluates a weighted sum of directed gain constraints. The coefficient
of each vertex in that sum is the incoming weight minus outgoing weight at its outcome,
counting flips incident to that vertex. The least coefficient bounds the contribution
of a probability vector from below. At a unique source we use its coefficient instead.
-/

@[expose] public section

namespace ScheduleCollusion.Tree

/-- Rooted tree and integer lottery, optionally with an auxiliary measure and a dual. -/
structure Table where
  parents : List Nat
  den : Nat
  gain : Nat
  width : Nat
  join : Bool
  rows : List (List Nat)
  dual : List (List Nat) := []

namespace Table

/-- Number of vertices, including the root at index zero. -/
def size (t : Table) := t.parents.length + 1

/-- Number of orientations. -/
def count (t : Table) := 2 ^ t.parents.length

/-- Parent of vertex j+1. -/
def parent (t : Table) (j : Nat) := t.parents.getD j 0

/-- Outcome obtained by changing just match j. -/
def flip (u j : Nat) := u ^^^ (1 <<< j)

/-- Loser of match j at outcome u. -/
def loser (t : Table) (u j : Nat) := if u.testBit j then t.parent j else j + 1

/-- List of unbeaten players. -/
def sources (t : Table) (u : Nat) :=
  let beaten := (List.range t.parents.length).map (t.loser u)
  (List.range t.size).filter fun i => !(beaten.contains i)

/-- Packed numerator at a player, with indices shifted by size for the auxiliary measure. -/
def pay (t : Table) (u i : Nat) :=
  let row := (t.rows.getD (u / 32) []).getD (u % 32) 0
  (row >>> (i * t.width)) % (1 <<< t.width)

/-- Total numerator at the endpoints of match j. -/
def pair (t : Table) (u j off : Nat) :=
  t.pay u (off + t.parent j) + t.pay u (off + (j + 1))

/-- Normalization, forced winners, gains and auxiliary constraints at one orientation. -/
def valid (t : Table) (u : Nat) : Bool :=
  ((List.range t.size).map (t.pay u)).sum == t.den &&
  (match t.sources u with
   | [i] => t.pay u i == t.den
   | _ => true) &&
  (!t.join || (t.pay u t.size == 0 &&
    ((List.range t.size).map fun i => t.pay u (t.size + i)).sum + t.pay u 0 == t.den)) &&
  (List.range t.parents.length).all fun j =>
    let v := flip u j
    decide (t.pair v j 0 ≤ t.pair u j 0 + t.gain) &&
      (!t.join || t.pair v j t.size == t.pair u j t.size)

/-- One block of at most 32 orientations. -/
def block (t : Table) (b : Nat) : Bool :=
  (List.range (min 32 (t.count - b * 32))).all fun i => t.valid (b * 32 + i)

/-- Every parent precedes its child, and the denominator is positive. -/
def header (t : Table) : Bool :=
  decide (0 < t.den) && (List.range t.parents.length).all fun j => decide (t.parent j ≤ j)

/-- Conjunction of the header and the first b blocks. -/
def batches (t : Table) : Nat → Bool
  | 0 => t.header
  | b + 1 => t.batches b && t.block b

/-- Check a complete upper witness. -/
def check (t : Table) := t.batches ((t.count + 31) / 32)

/-- Weight on the inequality from outcome u to its neighbour across match j. -/
def weight (t : Table) (u j : Nat) := (t.dual.getD u []).getD j 0

/-- Total multiplier of the allowed gain in the dual. -/
def cost (t : Table) :=
  ((List.range t.count).map fun u =>
    ((List.range t.parents.length).map (t.weight u)).sum).sum

/-- Signed coefficient of a probability in the sum of weighted gain inequalities. -/
def coeff (t : Table) (u i : Nat) : Int :=
  ((List.range t.parents.length).map fun j =>
    if t.parent j == i || j + 1 == i then
      (t.weight (flip u j) j : Int) - t.weight u j
    else 0).sum

/-- A lower bound for the contribution of a single outcome. -/
def floorCoeff (t : Table) (u : Nat) : Int :=
  match t.sources u with
  | [i] => t.coeff u i
  | _ => ((List.range t.size).map (t.coeff u)).foldl min (t.coeff u 0)

/-- Check that the weighted inequalities force the stated gain. -/
def checkDual (t : Table) : Bool :=
  t.header && decide (0 < t.cost) &&
    decide ((t.gain : Int) * t.cost ≤ ((List.range t.count).map t.floorCoeff).sum * t.den)

end Table
end ScheduleCollusion.Tree
