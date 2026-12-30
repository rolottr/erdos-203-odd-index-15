#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
rm -rf .lake/build

# Routed through scripts/gate_upstream.py: `--module Erdos203` sweeps the whole `Erdos203/` directory,
# so the bridge module and its quoted upstream import are scanned here as well.
python3 -O scripts/gate_upstream.py -- \
  --root . \
  --module Erdos203 \
  --module Erdos203.Main \
  --module Erdos203.Witnesses \
  --theorem Erdos203.erdos203_no_odd_order_index_le_15_hybrid \
  --theorem Erdos203.erdos203_no_odd_order_index_le_15_pure \
  --theorem Erdos203.erdos203_no_odd_order_index_le_15_multiplier \
  --theorem Erdos203.erdos203_no_odd_order_index_le_15_power_hybrid \
  --theorem Erdos203.witness_index_2 \
  --theorem Erdos203.witness_index_8 \
  --theorem Erdos203.witness_index_10 \
  --theorem Erdos203.witness_index_14 \
  --theorem Erdos203.witness_sanity_arithmetic \
  --theorem Erdos203.witness_all_four_classes_nonvacuous

# Kernel-checked link to the pinned upstream statement (google-deepmind/formal-conjectures at the
# commit pinned in lakefile.toml): `Erdos203/UpstreamCheck.lean` is gated like the other modules.
# The wrapper accepts exactly one flagged construct, the quoted numeric component of the upstream
# module name on the import line, and nothing else.
python3 -O scripts/gate_upstream.py -- \
  --root . \
  --module Erdos203.UpstreamCheck \
  --theorem Erdos203.UpstreamCheck.upstream_eq \
  --theorem Erdos203.UpstreamCheck.upstream_of_instanceAt \
  --theorem Erdos203.UpstreamCheck.instanceAt_of_upstream \
  --theorem Erdos203.UpstreamCheck.properlyCoveredBy.coveredBy \
  --theorem Erdos203.UpstreamCheck.upstream_of_properCover \
  --theorem Erdos203.UpstreamCheck.not_coveredBy \
  --theorem Erdos203.UpstreamCheck.not_properlyCovered \
  --theorem Erdos203.UpstreamCheck.not_exists_admissible_cover \
  --theorem Erdos203.UpstreamCheck.no_admissible_finite_cover \
  --theorem Erdos203.UpstreamCheck.no_single_admissible_cover \
  --theorem Erdos203.UpstreamCheck.witness_admissible_23

# Planted failures and their corrected twins for the upstream link (must reject, must compile).
python3 -O scripts/bridge_check.py --self-test
python3 -O scripts/bridge_check.py

python3 -O scripts/gen_cert_odd15.py --self-test
python3 -O scripts/emit_lean_cert.py --cert data/cert_odd15_hybrid.json --self-test

TMPBIN="$(mktemp -d)"
trap 'rm -rf "$TMPBIN"' EXIT
cc -O2 -Wall -Wextra -Werror scripts/track1_hunt.c -o "$TMPBIN/track1_hunt"
"$TMPBIN/track1_hunt" --self-test
cc -O2 -Wall -Wextra -Werror scripts/track1_large.c -o "$TMPBIN/track1_large"
"$TMPBIN/track1_large" --self-test

for source in Erdos203/*.lean; do
  module="${source%.lean}"
  module="${module//\//.}"
  lake env leanchecker "$module"
  echo "PASS individual replay $module"
done

{
  echo 'import Erdos203'
  echo 'import Erdos203.UpstreamCheck'
  awk '$1 == "--theorem" {print "#print axioms", $2}' verify.sh
} > "$TMPBIN/Axioms.lean"
lake env lean "$TMPBIN/Axioms.lean" | tee "$TMPBIN/axioms.txt"
python3 scripts/check_axioms.py "$TMPBIN/axioms.txt"
bash gate0/verify.sh
sha256sum --strict -c SHA256SUMS
python3 scripts/check_release.py
