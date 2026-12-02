#!/usr/bin/env bash
set -euo pipefail

review_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
toolchain=leanprover/lean4:v4.33.1
formal_conjectures_pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53

case "${1:-}" in
  erdos1|latin) scope=$1 ;;
  *) printf 'Usage: %s {erdos1|latin}\n' "$0" >&2; exit 2 ;;
esac

: "${OMA_FC:?Set OMA_FC to the pinned Formal Conjectures checkout}"
if [[ $(git -C "$OMA_FC" rev-parse HEAD) != "$formal_conjectures_pin" ]]; then
  printf 'Expected Formal Conjectures at %s\n' "$formal_conjectures_pin" >&2
  exit 2
fi

source_dir="$review_dir/followup/$scope"
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
cp "$source_dir/"*.lean "$source_dir/"*.py "$build_dir/"

export ELAN_TOOLCHAIN="$toolchain"
export PYTHONDONTWRITEBYTECODE=1
mathlib_path=$(cd -- "$OMA_FC" && lake env printenv LEAN_PATH)
cd -- "$build_dir"

check() {
  local module=$1
  local limit=${2:-2400}
  lean -j1 -M"$limit" -o "$module.olean" "$module.lean"
}

case "$scope" in
  erdos1)
    export LEAN_PATH="$build_dir:$mathlib_path"
    python3 search.py 148 2200
    python3 search.py 149 5500
    check Lower148
    check Engine 2650
    check Rank148
    check Search148 2300
    check Ladder149
    check Rank149 2600
    check Search149 2500
    check Ladder150
    check Profile141 2500
    ;;
  latin)
    cp "$review_dir/lean/LatinSquareOrderNineCyclicPrefix.lean" .
    export LEAN_PATH="$build_dir"
    python3 latin_family_tables.py
    python3 latin_signed_search.py
    python3 latin_short_five.py
    for module in LatinSquareOrderNineCyclicPrefix LatinSquareOrderNineFamilies \
      LatinSquareOrderNineCompleteness LatinSquareOrderNineTranscript \
      LatinSquareOrderNineSignedExample LatinSquareOrderNineMarked \
      LatinSquareOrderNineFive LatinShortFiveBase; do
      check "$module"
    done
    for batch in LatinShortFiveBatch*.lean; do
      check "${batch%.lean}"
    done
    check LatinShortFiveAll
    export LEAN_PATH="$build_dir:$mathlib_path"
    check LatinSquareOrderNineRegistered 2600
    check LatinSquareOrderNineResults 2600
    ;;
esac
