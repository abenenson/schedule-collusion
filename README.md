# Collusion on schedules

[Paper (PDF)](paper/schedule-collusion.pdf) · [LaTeX source](paper/schedule-collusion.tex) · [Main theorem](ScheduleCollusion/Pair.lean)

**How much can two players gain by reversing their match?**
The theorem [`alpha_pair`](ScheduleCollusion/Pair.lean) gives the least
possible worst-case gain on every finite nonempty schedule.
The price depends on which matches are scheduled. A **mark** is a match
whose loser lost exactly once. K is the maximum fractional matching weight
of the undirected marks over outcomes in which everyone lost at least once,
or zero if no such outcome exists.

| Schedule | Unrestricted pair price |
| --- | --- |
| Every component contains a cycle | 1 − 1/K |
| Three-vertex path | 1/2 |
| Five-vertex path | 1/6 |
| Five-vertex fork (a three-leaf star with one edge subdivided) | 1/13 |
| Any other schedule containing a tree component | 0 |

The three exceptions concern the **entire schedule**. Every
[tree on at least six players](ScheduleCollusion/Tree/Classification.lean)
and every [disconnected schedule with a tree component](ScheduleCollusion/Tree/Disconnected.lean)
admits a zero-gain rule. The monotone classification on trees remains open.
The tests in `pairPrice` use Mathlib's `SimpleGraph.pathGraph 3` and
`SimpleGraph.pathGraph 5` and the [named fork](ScheduleCollusion/Tree/Graphs.lean)
`forkGraph` with edges 01, 02, 03 and 14.

A schedule specifies which pairs play. Each result points from winner to loser.
If exactly one player is unbeaten, that player must win the lottery.
With several unbeaten players, the rule may even elect a defeated player.
A monotone rule never rewards a player for turning a win into a loss. A coalition
can change any subset of its internal results. Its gain is the increase in its
total probability of winning.

[The model](ScheduleCollusion/Model.lean) works on any finite vertex type.
Theorem `pairGain_iff` shows that checking one edge reversal suffices for
all coalitions of at most two. The equivalence `completeEquiv` identifies
complete schedules with round-robin tournaments.

## Pair gains

For every nonempty schedule without a tree component, the least pair gain
is **1 − 1/K**. The same optimum holds under monotonicity.
[Theorem 7](ScheduleCollusion/TheoremA.lean) proves both statements.
[The graph formula](ScheduleCollusion/Formula.lean) expresses K as
`J G - delta G`. Here J maximizes the score of an induced disjoint union
of isolates and odd cycles. Each isolate scores one and each cycle vertex
scores half. The deficiency def(G), called `delta G` in Lean, maximizes
|I| − |N(I)| over independent sets I.

On a complete schedule with at least three players the optimum is 1/3,
with or without monotonicity. [The proof](ScheduleCollusion/Complete.lean)
uses the random deletion rule from tournament-collusion.
Deleting a single match in a field of at least four players raises the
price to 1/2. On a disjoint union of cycles with n players the price is
1 − 2/n. [Both corollaries](ScheduleCollusion/Corollaries.lean) hold for
unrestricted and monotone rules.
[Every incomplete schedule without a tree component](ScheduleCollusion/Gap.lean)
forces gain at least 1/2. The [packing bound](ScheduleCollusion/Packing.lean)
weights the edges pointing to players who lost just once.

On [bipartite schedules](ScheduleCollusion/Bipartite.lean) in this domain,
K equals the ordinary matching number. On [regular schedules](ScheduleCollusion/Regular.lean)
of degree at least two the deficiency vanishes. Further bounds use the
[independence number](ScheduleCollusion/Sandwich.lean) and the
[largest vertex set inducing at most one edge per vertex](ScheduleCollusion/Sparse.lean).

On a star with m ≥ 2 leaves, the [monotone optimum](ScheduleCollusion/Star/Optimum.lean)
is (m − 1)/(m · 2^(m−2)). With three or more leaves the
[unrestricted optimum](ScheduleCollusion/Star/Free.lean) is zero.
Every [tree with a perfect matching](ScheduleCollusion/Tree/Perfect.lean)
has monotone price zero. On the [five-player path and fork](ScheduleCollusion/Tree/Monotone.lean)
the monotone prices are 1/6 and 1/8 respectively.
The [seven-player broom](ScheduleCollusion/Tree/Broom.lean) has monotone
price zero despite having no perfect matching. The [extension to more
leaves](paper/NOTES.md) is informal, with an [integer replay](scripts/check_brooms.py).

## Requiring an unbeaten winner

Under [source support](ScheduleCollusion/Supported.lean), only unbeaten
players may win whenever there are any. The [sharp pair price](ScheduleCollusion/SupportedPrice.lean)
is the same in both rule classes. With no tree component it remains
1 − 1/K. A component of order one or two gives price zero. Otherwise,
with r ≥ 1 tree components, the price is 1/(2r).

## Matching and cover duality

[The bipartite theorem](ScheduleCollusion/Konig.lean) constructs a matching
and a cover of equal size for any finite relation. [Fractional duality](ScheduleCollusion/Fractional.lean)
applies it to the bipartite double cover. Every finite simple graph admits
optimal edge and vertex weights in {0, 1/2, 1}, even when the competing
weights can be arbitrary nonnegative real numbers.

## Larger coalitions

A player and all its beaters can force that player to win when nobody
is unbeaten. The [ledger](ScheduleCollusion/Ledger/Model.lean) keeps every
such group of at most k players. Its maximum fractional packing mass
over sourceless outcomes is Kₖ, taken to be zero if there are no such
outcomes. [For Kₖ ≥ k + 1](ScheduleCollusion/Ledger/Optimum.lean), the
least unrestricted gain is exactly 1 − 1/Kₖ. The [pair ledger](ScheduleCollusion/Ledger/Two.lean)
is K. At k = 2 the general threshold is K ≥ 3. Theorem 7 covers every
schedule without a tree component, even below this threshold.

On [complete schedules with at least five players](ScheduleCollusion/Triple/Complete.lean),
K₃ is 5/3. The lower bound of Schneider, Schvartzman and Weinberg and the
[monotone walk rule](https://github.com/abenenson/tournament-collusion/tree/v1.0.0)
give triple price 2/5 in both classes.

On [bipartite schedules without tree components](ScheduleCollusion/Ledger/Bipartite.lean)
with matching number ν, Kₖ = ν for all k ≥ 2. For **2 ≤ k ≤ ν** both
prices equal **1 − 1/ν**. In particular a matching number of three
gives triple price 2/3. A fixed minimum vertex cover determines the
lottery whenever everyone has lost at least once.

On [the complete bipartite schedule with parts of size two and three](ScheduleCollusion/Example/Optimum.lean),
K₃ is two, yet the unrestricted triple price **6/11 exceeds 1/2**.
The monotone price is 2/3.

## Triple gains with a tree component

[The two prices agree](ScheduleCollusion/Triple/Classification.lean)
throughout this domain. With several tree components, or one of order at
most two, the price is zero for every coalition size.

Suppose exactly one component is a tree and that tree has at least three
vertices. With n ≥ 5 players **in total**, including players on cyclic
components, the least gain for coalitions of at most three is
**(n − 3)/(3n − 11)** in both rule classes.
[The tree triple law](ScheduleCollusion/Triple/Optimum.lean) uses actual
losses in the tree and one virtual loss per player elsewhere.
For n ≤ 4 in this sole-tree case, the price is 2/3 if three players can
be unbeaten together (the three-leaf star), and 1/2 otherwise (either path).

## How the tree proof works

The [integer checker](ScheduleCollusion/Tree/Check.lean) tests candidate lotteries
against every orientation and every reversal. [The tables](ScheduleCollusion/Tree/Data.lean)
use parent arrays rooted at player zero. The entry at index j is the parent of
player j + 1. The [checks](ScheduleCollusion/Tree/Seeds.lean) include auxiliary
measures for joining trees and weighted lower bounds for the three exceptional
trees. The [upper](ScheduleCollusion/Tree/Sound.lean) and
[lower](ScheduleCollusion/Tree/Dual.lean) soundness theorems transfer
these checks to real-valued lotteries. The [exact pair prices](ScheduleCollusion/Tree/Exceptions.lean)
are 1/2 on the three-vertex path, 1/6 on the five-vertex path and 1/13
on the five-vertex fork, under every labelling.

A [bridge](ScheduleCollusion/Tree/Bridge.lean) or
[shared vertex](ScheduleCollusion/Tree/Vertex.lean) can combine two zero rules.
The [centroid reduction](ScheduleCollusion/Tree/Prune.lean) bounds any minimal
counterexample by eleven vertices. [The small cases](ScheduleCollusion/Tree/Dispatch.lean)
use kernel-checked lists of branches and the certified lotteries.

To see a rooted witness in the paper's row order, run
`python3 -IB scripts/check_trees.py --show join0`. The output lists the
parents, denominator, winning children, lottery numerators and auxiliary
payments. Use `join1`, `join2` or `join3` for the other rooted witnesses.
For the three columns of Table 3 use `pathRows`, `fork` and `forkRows`.
Use `broomRows` for the seven-player tree in Proposition 11.
The [tree data](ScheduleCollusion/Tree/Data.lean) give the names of the
ordinary zero witnesses, including `tree11_140` for the largest case.

## From the paper to Lean

The paper cites release v1.0.0 of this repository,
<https://github.com/abenenson/schedule-collusion>. Its electronic supplement
is the certificate data under [`ScheduleCollusion/Tree`](ScheduleCollusion/Tree)
together with the notes in [`paper/NOTES.md`](paper/NOTES.md).

Names below are relative to `ScheduleCollusion`. The comparison with the
literature for complete triples at n = 3, 4 is separate from Corollary 16.

| Paper result | Declarations or proof location |
| --- | --- |
| 1. Pair classification | `alpha_pair`, `alpha_cyclic_monotone`, `Tree.alpha_tree_component`, `Tree.alpha_tree_other`, `alpha_pathGraph_three`, `alpha_pathGraph_five`, `alpha_forkGraph` |
| 2. Fractional duality | `Bipartite.konig`, `Fractional.weak`, `Fractional.duality` |
| 3. Pair packing bound | `ledger_bound` with `Kk_two` on every schedule. With a sourceless outcome also `K_attained` and `packing_bound` |
| 4. Removing sources | `remove_sources` |
| 5. Mark cover and selection | `strip` |
| 6. Graph formula | `support_le_J`, `low_cover`, `K_eq_J_sub_delta` |
| 7. No tree component | `alpha_cyclic`, `alpha_cyclic_monotone`, `K_complete` |
| 8. Missing matches, deletion and cycles | `half_le_gain`, `alpha_delete_one`, `alpha_two_regular` |
| 9. Large trees | `Tree.bridge`, `Tree.vertex_join`, `Tree.alpha_tree` |
| 10. Stars | `alpha_star_monotone`, `alpha_star` |
| 11. Monotonicity on trees | `Tree.alpha_path5_monotone`, `Tree.alpha_fork_monotone`, `Tree.alpha_perfect_monotone`, `broomSeven_example` |
| 12. Source support | `alpha_supported` |
| 13. Sparse sets and degree | `K_le_sparse`, `K_sandwich`, `sparse_le_missing`, `K_bipartite`, `K_regular`, `regular_lower` |
| 14. NP-hardness and APX-hardness | Paper only, §7 |
| 15. Ledger | `Hypergraph.duality`, `ledger_bound`, `Kk_two`, `alpha_ledger` |
| 16. Complete triples, n ≥ 5 | `Kk_complete_three`, `alpha_complete_triples` |
| 17. Bipartite schedules | `Kk_bipartite`, `alpha_bipartite` |
| 18. The gap on K₂,₃ | `K23_ledger`, `alpha_K23`, `alpha_K23_monotone` |
| 19. Triples with a tree component | `alpha_tree_trivial`, `alpha_tree_triples`, `alpha_tree_triples_monotone`, `alpha_triples_of_tree_component` |
| 20. Random schedules G(n, p) | Paper only, §10 |
| 21. Random regular schedules | Paper only, §10 |

The [graph isomorphisms](ScheduleCollusion/Tree/Graphs.lean)
`Tree.path3Iso`, `Tree.path5Iso` and `Tree.forkIso` identify the
certificate graphs with the public exceptions. To change labels,
use `bounds_congr` or `monotoneBounds_congr`.

## Using the library

Use Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
For version 1.0.0 add this dependency to `lakefile.lean`.

```lean4
require «schedule-collusion» from git "https://github.com/abenenson/schedule-collusion.git" @ "v1.0.0"
```

For `lakefile.toml`, use the equivalent dependency entry.

```toml
[[require]]
name = "schedule-collusion"
git = "https://github.com/abenenson/schedule-collusion.git"
rev = "v1.0.0"
```

## Build and check

Use Lean 4.36.0 and the committed Lake manifest. The dependencies include
[tournament-collusion v1.0.0](https://github.com/abenenson/tournament-collusion/tree/v1.0.0).
From the repository root run `bash scripts/check.sh` with Python 3.10 or later.
This builds every module with warnings fatal, audits headline axioms, compiles
the following example and replays the tree tables in Python. The
informal broom extension has a separate Python check. Lean checks
both lotteries on K₂,₃.

`pairPrice` is a noncomputable real specification using graph isomorphism
tests and suprema. The first projection of `alpha_pair` gives an attaining
rule with its guarantees. The [transport theorems](ScheduleCollusion/Transport.lean)
`bounds_congr` and `monotoneBounds_congr` handle any coalition size.
If you open both library namespaces, qualify `ScheduleCollusion.Rule`,
`ScheduleCollusion.Internal` and `ScheduleCollusion.MonotoneRule`.

```lean
import ScheduleCollusion

open ScheduleCollusion
open SimpleGraph

example {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    IsLeast (bounds G 2) (pairPrice G) :=
  alpha_pair G

example {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ r : ScheduleCollusion.Rule G, SourceConsistent r ∧ Gain r 2 (pairPrice G) :=
  (alpha_pair G).1

example {V : Type} [Fintype V] {G : SimpleGraph V} (e : G ≃g K23) :
    IsLeast (monotoneBounds G 3) (2 / 3) := by
  rw [monotoneBounds_congr e 3]
  exact alpha_K23_monotone

#check alpha_pathGraph_three
#check alpha_pathGraph_five
#check alpha_forkGraph
#check broomSeven_example
#check @Kk_bipartite
#check @alpha_bipartite
#check @Tree.alpha_tree
#check @Tree.alpha_tree_component
#check @Tree.alpha_perfect_monotone
#check Tree.alpha_path5_monotone
#check Tree.alpha_fork_monotone
#check @alpha_supported
#check @alpha_complete_triples
#check @alpha_triples_of_tree_component
#check @alpha_star_monotone
#check @alpha_tree_triples
#check @alpha_ledger
#check alpha_K23
#check @pairGain_iff
#check completeEquiv
#check @alpha_cyclic
#check @alpha_cyclic_monotone
#check @alpha_delete_one
#check @alpha_two_regular
#check @K_eq_J_sub_delta
#check @alpha_complete_monotone
#check @half_le_gain
#check @Bipartite.konig
#check @Fractional.duality
#check Tree.tree11_140_checked
#check Tree.fork_dual
```
