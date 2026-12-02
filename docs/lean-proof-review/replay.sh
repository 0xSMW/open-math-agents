#!/usr/bin/env bash
set -euo pipefail

review_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
toolchain=leanprover/lean4:v4.33.1
formal_conjectures_pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
mode=${1:-all}
case "$mode" in
  all|core|mathlib) ;;
  *) printf 'Usage: %s [all|core|mathlib]\n' "$0" >&2; exit 2 ;;
esac

if [[ "$mode" != core ]]; then
  : "${OMA_FC:?Set OMA_FC to the pinned Formal Conjectures checkout}"
  if [[ $(git -C "$OMA_FC" rev-parse HEAD) != "$formal_conjectures_pin" ]]; then
    printf 'Expected Formal Conjectures at %s\n' "$formal_conjectures_pin" >&2
    exit 2
  fi
fi

build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
core_lean=(lean "+$toolchain" -j1)

if [[ "$mode" != mathlib ]]; then
  for proof in Erdos1Witness PentagonalOrder23 CoilDoubleExtensions \
    WidthEightCertificates Erdos813WeightedAlteration DiophantineTripleDescent \
    Ramsey38CompactWitness; do
    "${core_lean[@]}" "$review_dir/lean/$proof.lean"
  done

  cp "$review_dir/lean/LatinSquareOrderNineCyclicPrefix.lean" "$build_dir/"
  (
    cd "$build_dir"
    export LEAN_PATH="$build_dir${LEAN_PATH:+:$LEAN_PATH}"
    "${core_lean[@]}" -o LatinSquareOrderNineCyclicPrefix.olean LatinSquareOrderNineCyclicPrefix.lean
    "${core_lean[@]}" "$review_dir/lean/LatinSquareOrderNineSixRows.lean"
  )
fi

if [[ "$mode" != core ]]; then
  cp "$review_dir/lean/Graham402Core.lean" "$build_dir/"
  (
    cd "$build_dir"
    "${core_lean[@]}" -DmaxRecDepth=10000 -o Graham402Core.olean Graham402Core.lean
  )
  (
    cd "$OMA_FC"
    export ELAN_TOOLCHAIN="$toolchain"
    lake env lean -j1 -M5000 "$review_dir/lean/Erdos1Attainment.lean"
    lake env lean -j1 -M3600 "$review_dir/lean/Erdos1Subcase.lean"
    lake env lean -j1 "$review_dir/lean/A247824Slope16.lean"
    GRAHAM402_CERT_DIR="$build_dir" lake env bash -c '
      export LEAN_PATH="$GRAHAM402_CERT_DIR${LEAN_PATH:+:$LEAN_PATH}"
      exec lean -j1 "$1"
    ' bash "$review_dir/lean/Graham402Mathlib.lean"
  )
fi
