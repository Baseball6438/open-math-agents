#!/usr/bin/env bash
set -euo pipefail
proof_dir="$(cd "$(dirname "$0")" && pwd)"
: "${LEAN_PATH:?Run this script using lake env bash inside the pinned formal-conjectures project}"
export LEAN_PATH="$proof_dir:$LEAN_PATH"
check() {
    lean -R "$proof_dir" -o "$proof_dir/$1.olean" "$proof_dir/$1.lean"
}
for m in Cofactor764 Pell Prime764 Result764 Transport UniqueSource BlockSieve WheelTransfer ForcedPrime ThirdPrimeRule TerminalForm TraceRecurrence; do
    check "$m"
done
for source in "$proof_dir"/WheelPart*.lean; do
    name="$(basename "$source" .lean)"
    check "$name"
done
check WheelFinal
check BalanceMillion
if [[ $# == 2 ]]; then
    python3 "$proof_dir/extract_balance.py" "$1" "$2"
    check PortableBalance
    check UnitaryDirect
else
    check Unitary764
fi
lean -R "$proof_dir" "$proof_dir/Audit.lean"
