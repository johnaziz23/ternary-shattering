#!/bin/sh
set -eu
cd "$(dirname "$0")/lean"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
lean --version
for mod in Certificate Graph Layer Stack Collision Record Orbit Deck Count Finite Extract Example Rate Main Sharp; do
    echo "Checking $mod"
    lean -j 3 -o "$out/$mod.olean" "$mod.lean" > "$out/$mod.log" || { cat "$out/$mod.log"; exit 1; }
    cat "$out/$mod.log"
    if grep -Eq 'sorryAx|warning:|error:' "$out/$mod.log"; then exit 1; fi
done
grep -Fxq "'Stack.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/Sharp.log"
for thm in finite forbidden; do
    grep -Fxq "'Stack.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/Finite.log"
done
grep -Fxq "'Stack.extraction' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/Extract.log"
grep -Fxq "'Stack.sharpSearch' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/Sharp.log"
