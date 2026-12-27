#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../lean"
export PATH="$HOME/.elan/bin:$PATH"
# Fetch exactly the imported Mathlib closures on a fresh checkout.
mapfile -t imports < <(sed -nE 's/^(public )?import (Mathlib[.][A-Za-z0-9_.]+)$/\2/p' ./*.lean | sort -u)
for name in "${imports[@]}"; do
    if [[ ! -f ".lake/packages/mathlib/.lake/build/lib/lean/${name//.//}.olean" ]]; then
        lake exe cache get "${imports[@]}"
        break
    fi
done
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if grep -nwE 'sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by' ./*.lean ../tests/*.lean; then exit 1; fi
lake build
# Each process inherits the pinned Lake environment. No replay is cached.
# Limit peak memory while enabling overlap of independent imports.
jobs=${E11_LEAN_JOBS:-2}
if [[ ! $jobs =~ ^[1-9][0-9]*$ ]]; then
    echo "E11_LEAN_JOBS must be a positive integer." >&2
    exit 2
fi
run_workers() {
    lake env xargs -0 -n 1 -P "$jobs" ../scripts/lean_worker.sh "$tmp"
}
printf '%s\0' ./*.lean | run_workers
lake env lean -DwarningAsError=true --stdin < ../tests/Inventory.lean > "$tmp/inventory.txt" || { cat "$tmp/inventory.txt"; exit 1; }
python3 ../scripts/audit_lean.py "$tmp"
probes=()
for probe in ../tests/*.lean; do
    [[ "$probe" != ../tests/Inventory.lean ]] || continue
    probes+=("$probe")
done
if (( ${#probes[@]} )); then
    printf '%s\0' "${probes[@]}" | run_workers
fi
