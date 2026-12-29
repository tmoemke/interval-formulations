#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Run from the repository root on Linux with bubblewrap and the pinned Lean release.
# Local checks do not include Palomar's isolated build or editorial review.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
lake build Challenge Solution
python3 - > "$work/targets" <<'PY'
import json
from pathlib import Path
if Path('lean-toolchain').read_text().strip() != 'leanprover/lean4:v4.37.0':
    raise SystemExit('Recheck Lake.CLI.Check.primitiveTargets for this toolchain.')
config = json.loads(Path('comparator.json').read_text())
if (config['challenge_module'], config['solution_module']) != ('Challenge', 'Solution'):
    raise SystemExit('Unexpected module names.')
if sorted(config['permitted_axioms']) != ['Classical.choice', 'Quot.sound', 'propext']:
    raise SystemExit('Unexpected axiom list.')
# Lake.CLI.Check.primitiveTargets in Lean 4.37.0, in Palomar export order.
primitives = """
Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam
""".split()
print('Quot', 'Quot.mk', 'Quot.lift', 'Quot.ind', *config['theorem_names'],
      *config['permitted_axioms'], *primitives, sep='\n')
PY
mapfile -t targets < "$work/targets"
lake env leanexport Challenge -- "${targets[@]}" > "$work/challenge.ndjson"
lake env leanexport Solution -- "${targets[@]}" > "$work/solution.ndjson"
(cd "$work" && sha256sum challenge.ndjson solution.ndjson)
lake comparator --config comparator.json \
  --challenge-from-export "$work/challenge.ndjson" \
  --solution-from-export "$work/solution.ndjson"
lake env con-ron --jobs=2 --verified "$work/solution.ndjson"
if [[ ${RUN_NANODA:-0} == 1 ]]; then
  python3 - "$work" <<'PY'
import json, sys
from pathlib import Path
work = Path(sys.argv[1])
axioms = json.loads(Path("comparator.json").read_text())["permitted_axioms"]
config = dict(use_stdin=False, export_file_path=str((work / "solution.ndjson").resolve()),
              permitted_axioms=axioms, unpermitted_axiom_hard_error=False,
              num_threads=2, nat_extension=True, string_extension=True)
(work / "nanoda.json").write_text(json.dumps(config))
PY
  lake env nanoda_bin "$work/nanoda.json"
fi
