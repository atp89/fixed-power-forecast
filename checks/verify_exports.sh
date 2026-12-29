#!/usr/bin/env bash
# Run only in a local checkout you trust. Lean source can execute code on import.
# This script requires the standard Comparator sandbox and never disables it.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
mapfile -t roots < <(python -c 'import json;print(*json.load(open("comparator.json"))["theorem_names"],sep="\n")')
targets=(Quot Quot.mk Quot.lift Quot.ind "${roots[@]}" propext Quot.sound Classical.choice
         Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
         Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList
         Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)
for name in Challenge Ray; do
  lake env leanexport "$name" -- "${targets[@]}" > "$out/$name.ndjson"
done
(cd "$out" && sha256sum Challenge.ndjson Ray.ndjson)
lake comparator --config comparator.json --challenge-from-export "$out/Challenge.ndjson" --solution-from-export "$out/Ray.ndjson"
lake env con-ron --verified --jobs=2 "$out/Ray.ndjson"
