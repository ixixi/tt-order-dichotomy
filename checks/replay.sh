#!/usr/bin/env bash
# Run after building both libraries with the pinned Linux toolchain.
# This runs local code. Use only in a checkout you trust.
set -euo pipefail
cd "$(dirname -- "${BASH_SOURCE[0]}")/../machine"
work=$(mktemp -d)
work=$(cd "$work" && pwd -P)
trap 'rm -rf -- "$work"' EXIT
export LEAN_ABORT_ON_PANIC=1

# An offline build may supply Lake's local package paths for pinned sources.
options=()
if [[ -n "${TT_LAKE_PACKAGES:-}" ]]; then
    options+=(--packages="$TT_LAKE_PACKAGES" --no-cache)
fi
lake "${options[@]}" build +TTOrder +TTOrderMachine TTOrderReview.Challenge TTOrderReview.Solution

# Replay the dependency closure of every audited project theorem together.
awk '/^#print axioms TTOrder\./{print $3}' ../checks/Verify.lean Audit.lean > "$work/all.names"
test -s "$work/all.names"
printf 'module\npublic import TTOrder\npublic import TTOrderMachine\n' > "$work/All.lean"
lake "${options[@]}" env bash -eu -o pipefail -c '
    cd "$1"
    mapfile -t names < all.names
    printf "Replaying %d project declarations\n" "${#names[@]}"
    lean -o All.olean All.lean
    LEAN_PATH="$PWD:$LEAN_PATH" leanexport All -- "${names[@]}" > complete.ndjson
    con-ron --verified --jobs=4 complete.ndjson
' bash "$work"

# Match the export targets of Lake.CLI.Check.compareIt in Lean 4.37.1.
# The comparison covers the general decision problem only.
targets=(Quot Quot.mk Quot.lift Quot.ind TTOrderReview.fixed_width_dichotomy
    propext Quot.sound Classical.choice
    Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
    Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
    String.ofList Char.ofNat List eagerReduce Nat String String.mk Char
    optParam autoParam semiOutParam outParam)
for part in Challenge Solution; do
    lake "${options[@]}" env leanexport "TTOrderReview.$part" -- "${targets[@]}" > "$work/$part.ndjson"
done
lake "${options[@]}" comparator --config=comparator.json \
    --challenge-from-export="$work/Challenge.ndjson" --solution-from-export="$work/Solution.ndjson"
lake "${options[@]}" env con-ron --verified --jobs=4 --compare "$work/Challenge.ndjson" "$work/Solution.ndjson"
