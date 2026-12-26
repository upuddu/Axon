#!/usr/bin/env bash
# Run after lake build. Check the actual composite types, including the
# one remaining obligation, and execute examples from the study notes.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d "$PWD/.axon.studies.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
./axon emit > "$work/Studies.lean"
cat >> "$work/Studies.lean" <<'LEAN'

open Nodes
example : Egypt.Claim ↔ EgyptFrontier.Claim :=
  ⟨Egypt.necessary EgyptExact.certified, Egypt.certified⟩
example : ∀ n : Nat, 2 < n → n ≤ 1000000 → Axon.Egypt.Solution n := RangeMillion.certified
example : EgyptClasses.Claim := EgyptClasses.certified
example : PairBound.Claim := PairBound.certified
example : ModStepTransfer.Claim := ModStepTransfer.certified
example : ModStepExample.Claim := ModStepExample.certified
example : ModStepEscape.Claim := ModStepEscape.certified
example : Late.Claim := Late.certified
example : ∀ n : Nat, 31 < n → n % 23584 = 23553 → Axon.Egypt.Solution n := by
  intro n hn eq
  have pair : Axon.Egypt.PairAt 1249921 31 312488 88 67 := by
    unfold Axon.Egypt.PairAt
    decide
  obtain ⟨x, _, _, rel, pos, ord, _, da, db, sum⟩ :=
    (EgyptLift.certified _ _ _ _ _ pair).2.2 n hn eq
  exact FamilySplit.certified n 31 x 88 67 (Nat.le_of_lt hn) rel pos ord da db sum

example : Packing.Claim := Packing.certified
example : PackingGap.Claim := PackingGap.certified
example : PackingSkyline.Claim := PackingSkyline.certified
example : Torus.Claim := Torus.certified
example : Tile.Claim := Tile.certified
example : Axon.Tile.sweep 1 4 [some false, none, some true] .clear = 16 := by decide
example : Axon.Torus.optimum 2 2 2
    (fun i j a b => if a == j && b == i then 0 else 1) = 2 := by decide
#print axioms Nodes.Egypt.certified
#print axioms Nodes.RangeMillion.certified
LEAN
lake env lean "$work/Studies.lean"
