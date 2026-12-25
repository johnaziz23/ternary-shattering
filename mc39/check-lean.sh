#!/bin/sh
set -eu
cd "$(dirname "$0")/lean"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
lean --version
for mod in Deck Base Gates Tree Layer Recursive Theorem; do
  echo "Checking $mod"
  lean -j 3 -o "$out/$mod.olean" "$mod.lean" >"$out/$mod.log" 2>&1 || { cat "$out/$mod.log"; exit 1; }
  cat "$out/$mod.log"
  if grep -Eq 'warning:|error:|sorryAx' "$out/$mod.log"; then exit 1; fi
done
for thm in recursiveBound upper converse sandwich; do
  grep -Fxq "'MC.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/Theorem.log"
done
leanchecker --fresh -v Theorem
echo 'Fresh kernel replay passed.'
