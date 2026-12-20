#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

python3 scripts/lean_gate.py \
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

python3 -O scripts/gen_cert_odd15.py --self-test
python3 -O scripts/emit_lean_cert.py --cert data/cert_odd15_hybrid.json --self-test

TMPBIN="$(mktemp -d)"
trap 'rm -rf "$TMPBIN"' EXIT
cc -O2 -Wall -Wextra -Werror scripts/track1_hunt.c -o "$TMPBIN/track1_hunt"
"$TMPBIN/track1_hunt" --self-test
cc -O2 -Wall -Wextra -Werror scripts/track1_large.c -o "$TMPBIN/track1_large"
"$TMPBIN/track1_large" --self-test
