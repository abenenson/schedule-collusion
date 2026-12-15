#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

shopt -s globstar
targets=(ScheduleCollusion)
for source in ScheduleCollusion/**/*.lean; do
  module=${source%.lean}
  targets+=("${module//\//.}")
done
lake build --wfail "${targets[@]}"

tmp=$(mktemp -d)
trap 'rm -f -- "$tmp/axioms" "$tmp/Readme.lean"; rmdir -- "$tmp"' EXIT
client=(lake env lean -DautoImplicit=false -DwarningAsError=true)
"${client[@]}" Verify.lean 2>&1 | tee "$tmp/axioms"

python3 -IB - "$tmp" <<'PY'
from pathlib import Path
import re
import sys

sys.path.insert(0, "scripts")
from check_trees import tables

expected = {
    "Tree." + name + suffix for name, t in tables()
    for suffix in (["_checked", "_dual"] if t["gain"] else ["_checked"])
}
expected.update({"pairGain_iff", "completeEquiv"})
expected.update({"Bipartite.deficient", "Bipartite.weak", "Bipartite.konig"})
expected.update({"Fractional.Matching.bound", "Fractional.weak", "Fractional.duality"})
expected.update({"remove_sources", "K_attained", "pair_crowning", "packing_bound", "packing_lower"})
expected.update({"NoTreeComponent.sourceless"})
expected.update({"two_le_K", "half_le_gain"})
expected.update({"complete_upper", "K_complete", "alpha_complete", "alpha_complete_monotone"})
expected.update({"J_attained", "support_le_J", "critical_set"})
expected.update({"match_independent", "score_sub_delta_le_K", "J_sub_delta_le_K"})
expected.update({"strip"})
expected.update({"low_cover", "residual_cover", "K_eq_J_sub_delta"})
expected.update({"budget_exists", "balanced_exists", "Balanced.throw"})
expected.update({"withSources_consistent", "withSources_monotone", "withSources_pair"})
expected.update({"monotone_upper", "alpha_cyclic", "alpha_cyclic_monotone"})
expected.update({"K_le_sparse", "K_sandwich", "J_sandwich"})
expected.update({"no_tree_of_degree", "delta_regular", "regular_independent", "K_regular", "regular_lower"})
expected.update({"matched_support_le_K", "K_bipartite"})
expected.update({"Star.center_zero", "Star.lower"})
expected.update({"Star.normalized", "Star.upper", "alpha_star_monotone"})
expected.update({"alpha_star"})
expected.update({"total_losses", "Internal.beaters_eq", "Flip.losses_succ", "Triple.loss_sum", "Triple.effective"})
expected.update({"Triple.two_marks", "Triple.lower"})
expected.update({"Triple.fair_gain", "Triple.units_gain"})
expected.update({"Triple.tally", "Triple.consistent", "Triple.gain", "Triple.monotone", "alpha_tree_triples", "alpha_tree_triples_monotone"})
expected.update({"Hypergraph.Packing.bound", "Hypergraph.weak", "Hypergraph.greatest", "Hypergraph.duality"})
expected.update({"ledger_attained", "Kk_le_card", "ledger_cover", "crown", "ledger_demand", "ledger_bound", "ledger_two_cover", "Kk_two"})
expected.update({"allocation_at", "LedgerAllocation.gain", "alpha_ledger"})
expected.update({"K23.represented", "K23_ledger", "K23.lower", "K23.lower_monotone"})
expected.update({"K23.checked", "K23.sound", "alpha_K23", "alpha_K23_monotone"})
expected.update({"Tree.Table.represented", "Tree.Table.play_injective", "Tree.Table.flip_match", "Tree.Table.flip_word", "Tree.Table.source_singleton", "Tree.Table.check_row"})
expected.update({"Tree.Table.sound", "Tree.Table.force"})
expected.update({"Tree.bounds_congr", "Tree.alpha_path3", "Tree.alpha_path5", "Tree.alpha_fork", "Tree.alpha_path3_of_iso", "Tree.alpha_path5_of_iso", "Tree.alpha_fork_of_iso"})
expected.update({"Tree.alpha_tree_component"})
expected.update({"Tree.bridge", "Tree.vertex_join"})
expected.update({"Tree.linked_fits", "Tree.centroid", "Tree.Fits.separate"})
expected.update({"Tree.Fits.labels", "Tree.Labels.localize", "Tree.Drawing.full", "Tree.View.seed", "Tree.Fits.seed"})
expected.update({"Tree.menus_complete", "Tree.Obstacle.reduced", "Tree.Obstacle.bounded"})
expected.update({"Tree.zero_of_easy", "Tree.alpha_tree", "Tree.alpha_tree_other"})
expected.update({"alpha_pair"})
expected.update({"K_two_regular", "K_delete_one", "sparse_le_missing"})
expected.update({"alpha_delete_one", "alpha_two_regular"})
expected.update({"bounds_congr", "monotoneBounds_congr", "Kk_complete_three", "alpha_complete_triples"})
expected.update({"alpha_tree_trivial", "alpha_triples_of_tree_component"})
expected.update({"Tree.alpha_perfect_monotone"})
expected.update({"Tree.Table.sound_with_throws", "Tree.alpha_path5_monotone", "Tree.alpha_fork_monotone"})
expected.update({"uniform_upper", "Supported.lower", "Supported.mix", "alpha_supported"})
expected.update({"Tree.path3Iso", "Tree.path5Iso", "Tree.forkIso", "alpha_pathGraph_three", "alpha_pathGraph_five", "alpha_forkGraph"})
expected.update({"Kk_bipartite", "alpha_bipartite"})
expected.update({"broomSeven_example"})
tmp = Path(sys.argv[1])
axiom = r"(?:propext|Classical\.choice|Quot\.sound)"
allowed = rf"depends on axioms:\s*\[\s*{axiom}(?:\s*,\s*{axiom})*\s*\]"
report = rf"'ScheduleCollusion\.([\w.]+)'\s+(?:{allowed}|does not depend on any axioms)"
names = []
for entry in re.split(r"\n(?=')", (tmp / "axioms").read_text().strip()):
    match = re.fullmatch(report, entry.strip())
    if not match:
        sys.exit(f"Invalid axiom report: {entry!r}")
    names.append(match[1])
if sorted(names) != sorted(expected):
    sys.exit(f"Expected exactly one report per headline. Got {len(names)}: {names}")
print(f"Verified {len(names)} headline axiom reports.")

examples = re.findall(r"^```lean\n(.*?)^```$", Path("README.md").read_text(), re.M | re.S)
if len(examples) != 1 or "import ScheduleCollusion\n" not in examples[0]:
    sys.exit("Expected one Lean consumer example")
(tmp / "Readme.lean").write_text(examples[0])
PY

"${client[@]}" "$tmp/Readme.lean"
python3 -IB scripts/check_trees.py
python3 -IB scripts/check_brooms.py
