#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

reject() {
  local reason=$1 status=0
  shift
  "$@" > "$work/plant" 2>&1 || status=$?
  if [[ $status != 10 ]] || ! grep -Fq "VIOLATION: $reason" "$work/plant"; then
    cat "$work/plant"
    echo "Expected rejection for $reason, got status $status" >&2
    exit 1
  fi
  echo "PASS rejected planted fault ($reason)"
}

reject 'standard residual' python3 -O hybrid/verify.py --self-test
reject 'exhausted residual' python3 -O hybrid/replay.py --self-test
python3 -O hybrid/verify.py --control
python3 -O hybrid/replay.py --control
python3 -O hybrid/verify.py
python3 -O hybrid/replay.py > "$work/certificate"
cmp hybrid/certificate.txt "$work/certificate"
echo 'PASS hybrid C and Python replays'

reject 'incomplete pool' python3 -O periods/verify.py --drop
reject 'conditional bound' python3 -O periods/verify.py --bound
reject '360 hits' python3 -O periods/verify.py --hits
reject 'rational sum' python3 -O periods/verify.py --sum
python3 -O periods/verify.py

cd lattices
for prog in search replay gcds; do
  g++ -O3 -std=c++17 -ftrapv "$prog.cpp" -lgmpxx -lgmp -o "$work/$prog"
done
reject 'uncovered=1 first=(17, 1)' python3 -O verify.py --plant
python3 -O verify.py --control
reject 'uncovered (17,0)' "$work/search" --plant
"$work/search" --self-test
reject 'replay mismatch' "$work/replay" --plant
"$work/replay" | cmp witness.txt -
head -n 1006 census.txt > "$work/low"
"$work/replay" --inventory | cmp "$work/low" -
"$work/search" --calibrate | cmp calibration.txt -
"$work/search" --small | cmp small.txt -
"$work/search" --extensions | cmp extensions.txt -
cat calibration.txt small.txt > "$work/maxima"
python3 -O verify.py --canonical | cmp "$work/maxima" -
python3 -c 'import json
for lattice, n in sorted(json.load(open("gcds.json")).items()):
    print(lattice,n)' > "$work/gcds.txt"
"$work/gcds" | cmp "$work/gcds.txt" -
python3 -O verify.py
echo 'PASS lattice C++ and Python replays'
