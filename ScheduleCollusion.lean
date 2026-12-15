module

public import ScheduleCollusion.Pair
public import ScheduleCollusion.Corollaries
public import ScheduleCollusion.Bipartite
public import ScheduleCollusion.Star.Optimum
public import ScheduleCollusion.Star.Free
public import ScheduleCollusion.Triple.Optimum
public import ScheduleCollusion.Ledger.Optimum
public import ScheduleCollusion.Ledger.Bipartite
public import ScheduleCollusion.Example.Optimum
public import ScheduleCollusion.Triple.Complete
public import ScheduleCollusion.Triple.Classification
public import ScheduleCollusion.Tree.Perfect
public import ScheduleCollusion.Tree.Monotone
public import ScheduleCollusion.Tree.Broom
public import ScheduleCollusion.SupportedPrice

/-!
# Collusion on schedules

In the namespace `ScheduleCollusion`, start with `alpha_pair` for the
unrestricted pair price on every nonempty finite schedule. When every
component contains a cycle, `alpha_cyclic` and `alpha_cyclic_monotone`
attain the same price. The graph formula for `K` is `K_eq_J_sub_delta`.
For the stronger requirement that only sources may win when any exist,
see `alpha_supported`.

For larger coalitions, `alpha_ledger` gives a sufficient condition for
the packing bound to be sharp. On bipartite schedules without tree components,
`alpha_bipartite` covers all coalition sizes from two to the matching
number, including for monotone rules. The sole-tree formula `alpha_tree_triples`
is part of `alpha_triples_of_tree_component`, which covers every schedule
with a tree component. See also `alpha_complete_triples` and `alpha_K23`.
-/
