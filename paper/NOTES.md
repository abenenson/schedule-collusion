# Collusion on schedules — proof details

## Triple gains with a tree component

Assume exactly one component is a tree T, with at least three vertices, and
let **n count all players**, n ≥ 5. Use actual losses in T and one virtual
loss per other player. In this section a source has zero such losses, a low
player at most one and a high player at least two. The sum is n − 1. Thus
the excess over one among high players equals the number of sources minus
one. Put d = 3n − 11, x = (n − 4)/d, y = 1/d and g = x + y. At two sources
pay x to each, zero to the sole double loser and y to the rest. With three
or more sources split uniformly among low players. With one source elect it.

An effective change involves k = 2 or 3 insiders, at least one of whom has a
loss on each side. Outsider records and the sum of inside losses are fixed.
Order the two outcomes by increasing source count s. Write i for the initial
inside source count and b for the indicator of an inside double loser when
s = 2. Let P,Q be the coalition's old and new masses. Both signs matter.

### Case 1. One source initially

Initially all other records equal one. At one source on both sides the
coalition keeps its mass, since all outside records agree. With a second
source the unique double loser must be inside. If the first source was
inside, both new sources are inside, and the new mass is at least
2x = 1 − g. If it was outside, only one source is inside, leaving room
for at most one single loss as well as the double loser. The new mass
is at most x + y = g.

Reaching three or more sources requires at least two new inside sources.
An effective change keeps at least one beaten insider. Thus k = 3, both
new sources are inside and the old one was outside. The three old single
losses concentrate on one player. The coalition goes from zero to
2/(n − 1), at most g because (n − 1)(n − 3) − 2d = (n − 5)².

### Case 2. Two sources initially

With two sources on both sides i and b are fixed by outsider records.
For a crossing to three or more, at most k − 1 sources can be inside.
Thus i ≤ 1. With i = 1 we need k = 3 and two final inside sources.
With i = 0 at least one new source is inside. The old sum of inside
losses k − i + b forces at least one high insider after the crossing.
Initially 1 − b outsiders are high and they stay high. Hence the final
number of low players is at least n − 2 in the table (at most one high
insider if b = 0 by the loss sum, at most two otherwise). It is at most
n − 1. A single low player therefore receives at least 1/(n − 1) ≥ y.

| s before → after | i | b | P | bounds on Q | Q − P at most | P − Q at most |
|---|---|---|---|---|---|---|
| 2 → 2 | any | 0 or 1 | ix + (k − i − b)y | P | 0 | 0 |
| 2 → ≥3 | 1 | 0 | x + 2y | [y, 2/(n − 2)] | 2/(n − 2) − g | x + y |
| 2 → ≥3 | 1 | 1 | x + y | [y, 2/(n − 2)] | 2/(n − 2) − g | x |
| 2 → ≥3 | 0 | 0 | ky | [y, (k − 1)/(n − 2)] | (k − 1)(1/(n − 2) − y) | (k − 1)y |
| 2 → ≥3 | 0 | 1 | (k − 1)y | [y, (k − 1)/(n − 2)] | (k − 1)(1/(n − 2) − y) | (k − 2)y |

For the first increase bound, 1/(n − 2) ≤ g reduces to (n − 4)² + 1 ≥ 0.
For the second, 2/(n − 2) − 2y ≤ g reduces to n² − 9n + 24 ≥ 0,
which equals (n − 5)(n − 4) + 4 ≥ 0. Also 2y ≤ g.

### Case 3. At least three sources on each side

The outside low count r is fixed. Use u,v for the inside low counts
in order of increasing mass, exchanging the outcomes if needed. Each
mass is the corresponding count divided by r plus that count.

| Source counts | Inside sources | Double loser | u,v | Absolute change at most |
|---|---|---|---|---|
| ≥3, ≥3 | arbitrary | unrestricted | 1 ≤ u ≤ v ≤ 3 | 3/(r + 3) − 1/(r + 1) |
| ≥3, ≥3 | zero on lower side | unrestricted | 0 = u ≤ v ≤ 2 | 2/(r + 2) |

The first bound is at most 1/3 since (r − 1)² + 2 ≥ 0, and 1/3 ≤ g.
In the second row inside losses total at least 2k, so there must still be
a high insider on the other side. All sources on the lower side are outside,
giving r ≥ 3. Also 2(n − r) ≤ n − 1, giving r ≥ ⌈(n + 1)/2⌉. For n ≤ 7 use
2/5 ≤ g, and for n ≥ 8 use r ≥ 5 and 2/7 < 1/3.

A three-vertex path together with a triangle has no sourceless outcome.
The sole-tree formula gives a triple price of 3/7 for these six players.

## The marked graph and the induced support

**Leaf-stripping lemma (Lemma 5).** Fix an outcome and a set S. For every
edge pointing to a player with just one loss, call that edge a mark.
There are payments in [0, 1] vanishing off S that cover every mark internal
to S to at least one. Their sum equals the score of a selection in S.
The selected vertices induce isolates and chordless cycles, scoring one
per isolate and half per cycle vertex. Each selected vertex has lost
exactly once in the whole outcome, to a player in S.

Pick x with no outgoing mark in S. If no mark enters x in S either,
delete x and recurse. Otherwise let y → x be its only incoming mark.
Pay y one unit and delete x and y. This covers every removed mark.
Recurse and add x to the selection as an isolate. Indeed x lost only
to y and every vertex selected by recursion lost only to a player in
the smaller domain. Neither endpoint of a putative edge joining x to
the recursive selection could have lost it.

If every vertex has an outgoing mark, counting shows each has just one
incoming and one outgoing mark in S. These directed cycles exhaust the
losses of all vertices in S, so there are no further edges there. Select
all of S and pay half to each vertex.

**Application in Theorem 6.** With no tree component take an independent
set X of maximum deficiency, put Y = N(X) and let Z be the remainder.
Write B = J − |X|. Pay one to each vertex of Y. In Z let L be the set
of one-loss players and R the members of L beaten by Z ∖ L. Pay one to
each member of R. Every uncovered mark now lies in L ∖ R.

1. Apply the lemma in L ∖ R. Add R to the resulting selection. Every
   member of R lost outside L and every previously selected vertex lost
   within L ∖ R, so these additions are isolates. The total cost in Z
   equals the enlarged score.
2. Replace each even cycle by its alternate vertices. These become isolates
   with the same score. Add X as isolates, since no edge joins X to Z.
   The resulting score is at most J, so the cover in Z costs at most B.
   With Y included this gives the upper bound |Y| + B = J − def(G).

For monotonicity when |L| > B, any top-up supported on L respecting the
unit caps works. Each low player gets at least B + 1 − |L| because the other
|L| − 1 payments are at most one each. If the low count falls below B
after one reversal it has fallen by just one. The new total available to
high players is then B + 1 − |L|, so even receiving that entire amount
cannot improve the thrower's share.

## An informal extension of the seven-player broom

**Outside Lean.** Attach m ordinary leaves and one arm o–a–b–c to
a centre o. For m ≥ 3 this tree has monotone pair price zero, even
though a matching misses at least m − 1 leaves. The m = 3 instance is
the Lean theorem `broomSeven_example`. The following direct witness
handles m ≥ 4. The [integer replay](../scripts/check_brooms.py) reads
this table and checks the affine identities and inequalities below.

The row lists the arm edges won by the endpoint farther from o, in
order from o. The column counts ordinary leaves beating o. In each cell
the six digits are payments to o, **each** winning leaf, **each** losing
leaf, a, b, c. The suffix names the recipient of another m − 4 units,
where w is the sole winning leaf and a dash means no adjustment.
The denominator is m − 1.

| Arm | 0 | 1 | 2 | ≥3 |
| --- | --- | --- | --- | --- |
| ∅ | 300000 o | 030000 w | 000102 a | 000300 b |
| 1 | 000300 a | 001000 - | 010100 a | 000300 b |
| 2 | 000003 c | 001000 - | 010010 a | 000030 b |
| 12 | 000030 b | 001000 - | 010010 a | 000030 b |
| 3 | 300000 o | 120000 w | 100002 a | 100200 c |
| 13 | 300000 o | 120000 w | 010100 a | 000300 c |
| 23 | 000003 c | 001000 - | 010001 a | 000021 c |
| 123 | 000003 c | 001000 - | 010010 a | 000030 c |

Every unique source corresponds to orienting the tree outwards from it.
For zero winning leaves the forced rows are ∅, 1, 12, 123 for o, a, b, c
respectively. A sole winning leaf is forced only in row ∅. The table
pays each forced winner m − 1. To check totals multiply leaf payments
by their multiplicities. The result is affine in m − 4 because the
losing-leaf entry is constant, the winning-leaf entry varies only for
one winner, and both vanish in the last column.

In a step one column right, o throws to a leaf. In a step adding an
arm index the nearer player throws to the farther one. In each case
the two payments have constant sum and the thrower's payment cannot
increase. This proves both directions, since the other player's change
has the opposite sign. Within the last column a leaf reversal changes
neither endpoint's payment. All tests are affine, so it suffices to
check equalities at m = 4 and 5, and inequalities at m = 4 with
nonnegative slope of the slack. The replay also tests every labelled
orientation and directed reversal at m = 4, 5, 6 and 10.

## Paper theorems outside the Lean scope

The paper gives separate proofs of the complexity and random-graph results.
The following articles supply their main inputs.

- For NP-hardness and APX-hardness via maximum independent set on graphs
  of maximum degree three and a twin expansion to degree six,
  P. Alimonti and V. Kann, [Some APX-completeness results for cubic graphs](https://doi.org/10.1016/S0304-3975%2898%2900158-3),
  *Theoretical Computer Science* **237** (2000), 123–134.
- For the clique-number method on the complement in the fixed-p model,
  B. Bollobás and P. Erdős, [Cliques in random graphs](https://doi.org/10.1017/S0305004100053056),
  *Mathematical Proceedings of the Cambridge Philosophical Society* **80** (1976), 419–427.
- For the lower-degree range in the regular model, A. M. Frieze and T. Łuczak,
  [On the independence and chromatic numbers of random regular graphs](https://doi.org/10.1016/0095-8956%2892%2990070-E),
  *Journal of Combinatorial Theory, Series B* **54** (1992), 123–132.
- For the independence lower bound in the uniform d-regular model with
  d → ∞ and d ≤ n^(1−η) for fixed η > 0, C. Cooper, A. Frieze, B. Reed and
  O. Riordan, [Random regular graphs of non-constant degree: independence and chromatic number](https://doi.org/10.1017/S0963548302005254),
  *Combinatorics, Probability and Computing* **11** (2002), 323–341.
