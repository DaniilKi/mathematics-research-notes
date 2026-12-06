#!/bin/bash
# Replays all Lean files of this unit through the resource gate, one at a time (about 5 minutes in total).
# Order matters: Identities, Banach, BanachR and Main write build/*.olean which later files import
# (Banach <- BanachR; Identities, Banach, BanachR, Main <- MainReal; Main, Euler, Criterion import Identities/Banach as needed).
# Run from a Lake project with Mathlib (Lean 4.35.0-rc3, Mathlib rev c55e6e786f49471c72fbddbec5415808896aec1e);
# each file is compiled with `lake env lean -j 1 -M 6000`. The shipped .out files were produced through a resource gate
# that prefixes a first line "leanrun: ..." and ends with "leanrun: exit 0"; this script writes the same two lines itself.
D="$(cd "$(dirname "$0")" && pwd)"
run() { # run <file> [lean options]
  f="$1"; shift
  echo "leanrun: compiling lean/$(basename "$f")"
  lake env lean -j 1 -M 6000 "$f" "$@"; rc=$?
  echo "leanrun: exit $rc"; return $rc
}
mkdir -p "$D/build"
export LEAN_PATH="$D/build"
for f in Identities Banach BanachR Main; do run "$D/$f.lean" --root="$D" -o "$D/build/$f.olean" > "$D/$f.out" 2>&1 || exit 1; done
for f in MainReal Euler Criterion Small; do run "$D/$f.lean" > "$D/$f.out" 2>&1 || exit 1; done
for f in Identities Banach BanachR Main MainReal Euler Criterion Small; do
  if grep -q "sorry" "$D/$f.out" || ! grep -q "leanrun: exit 0" "$D/$f.out"; then echo "FAIL $f"; exit 1; fi
done
echo "PASS replay (see lean/*.out; every axioms line must read [propext, Classical.choice, Quot.sound])"
