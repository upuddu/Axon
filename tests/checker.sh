#!/bin/sh
# Exercise the actual Lean checker with no Lake dependencies.
set -eu
cd "$(dirname "$0")/.."
work=$(mktemp -d "$PWD/.axon.check.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
export LEAN_PATH="$work"
mkdir Nodes
cp ../Axon.lean .
lean -o Axon.olean Axon.lean

fixture() {
  id=$1
  shift
  printf '%s\n' "$@" > "Nodes/$id.lean"
  lean -o "Nodes/$id.olean" "Nodes/$id.lean"
}

fixture A 'def Nodes.A.Claim : Prop := True'
fixture B 'import Nodes.A' 'namespace Nodes.B' 'def Claim : Prop := True' \
  'def Plan : Prop := Nodes.A.Claim → Claim'
fixture C 'import Nodes.A' 'import Nodes.B' 'namespace Nodes.C' \
  'def Claim : Prop := True' 'def Plan : Prop := Nodes.A.Claim → Nodes.B.Claim → Claim' \
  'theorem proof (h : Nodes.A.Claim) : Nodes.B.Claim → Claim := fun _ => h'
fixture D 'def Nodes.D.Claim : Prop := True' 'theorem Nodes.D.proof : Nodes.D.Claim := True.intro'
fixture Hole 'set_option warn.sorry false' 'def Nodes.Hole.Claim : Prop := False' 'theorem Nodes.Hole.proof : Nodes.Hole.Claim := by sorry'
fixture Fake 'axiom gap : False' 'def Nodes.Fake.Claim : Prop := False' \
  'theorem Nodes.Fake.proof : Nodes.Fake.Claim := gap' 'def Nodes.Moved.Claim : Prop := True'
fixture Hidden 'axiom n : Nat' 'def Nodes.Hidden.Claim : Prop := n = n'

fixture Stale 'import Nodes.A' 'namespace Nodes.Stale' 'def Claim : Prop := True' \
  'def Plan : Prop := Nodes.A.Claim → Claim' 'theorem proof : Claim := True.intro'
fixture Twice 'import Nodes.A' 'namespace Nodes.Twice' 'def Claim : Prop := True' \
  'def Plan : Prop := Nodes.A.Claim → Nodes.A.Claim → Claim'
fixture Alias 'namespace Nodes.Alias' 'def Claim : Prop := True' \
  'theorem proof : True → Claim := fun h => h'
fixture Helper 'def helper := 0'

cat > Check.lean <<'EOF'
import Axon
import Nodes.C
import Nodes.D
import Nodes.Hole
import Nodes.Fake
import Nodes.Hidden
import Nodes.Stale
import Nodes.Twice
import Nodes.Alias
import Nodes.Helper
open Lean

def reject (check : MetaM Unit) (expected : String) : MetaM Unit := do
  try
    withoutModifyingEnv check
  catch ex =>
    if (← ex.toMessageData.toString).contains expected then return
    throw ex
  throwError "audit succeeded despite expected error: {expected}"

run_meta do
  reject (Axon.audit [("A", []), ("B", ["A"]), ("C", ["B", "A"])]) "expected"
  reject (Axon.audit [("Hole", [])]) "sorryAx"
  reject (Axon.audit [("Fake", [])]) "forbidden axiom gap"
  reject (Axon.audit [("Hidden", [])]) "forbidden axiom n"
  reject (Axon.audit [("Moved", [])]) "must be declared in module"
  reject (Axon.audit [("B", [])]) "expected"
  reject (Axon.discover ["Stale"]) "disagrees"
  reject (Axon.discover ["Twice"]) "duplicate dependency"
  reject (Axon.discover ["Alias"]) "expected"
  Axon.discover ["Helper", "C", "A", "B", "D"]
  Axon.audit [("A", []), ("B", ["A"]), ("C", ["A", "B"]), ("D", [])]

-- A is shared. B needs a reduction. C inherits both obligations exactly once.
example : Nodes.A.Claim → (Nodes.A.Claim → Nodes.B.Claim) → Nodes.C.Claim := Nodes.C.certified
example : Nodes.D.Claim := Nodes.D.certified
EOF

lean Check.lean > actual || { cat actual; exit 1; }
diff -u - actual <<'EOF'
AXON_NODE C proof A B
AXON_NODE A open
AXON_NODE B plan A
AXON_NODE D proof
AXON A open
AXON B open
AXON C reduced
AXON D proved
EOF
