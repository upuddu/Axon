#!/usr/bin/env bash
# Run in a throwaway project. Never touch the user's graph.
set -euo pipefail
cd "$(dirname "$0")/.."
./axon validate
work=$(mktemp -d "$PWD/.axon.cli.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cp axon Axon.lean lakefile.toml lake-manifest.json lean-toolchain "$work/"
ln -s "$PWD/target" "$work/target"
cd "$work"
mkdir Nodes
touch axon.tsv

reject() {
    local reason=$1
    shift
    if ./axon "$@" >log 2>&1 || ! grep -Fq "$reason" log; then
        echo "Expected '$reason' from $*" >&2
        cat log >&2
        exit 1
    fi
}

./axon add A 'First premise' True
./axon add B 'First reduction' True A
./axon add C 'Second reduction' True A
./axon add D 'Shared subgraph' True B C
./axon add E 'Other root' True
./axon link E A
./axon source E https://example.org
./axon show E | grep -F 'https://example.org'
./axon roots | diff -u <(printf 'D  Shared subgraph\nE  Other root\n') -
./axon leaves D | diff -u <(echo A) -
./axon order D | diff -u <(printf 'A\nB\nC\nD\n') -
./axon tree D | grep 'A ↩'
./axon why A | grep 'D ↩'
./axon mermaid E | grep -F 'n4 --> n0'
cp axon.tsv before
reject 'cycle' link A D
reject 'cycle' link A A
reject 'duplicate edge' link B A
reject 'unknown node' link D Unknown
reject 'duplicate ID' add A Again False
reject 'invalid ID' add ../X Escape True
reject 'unlink incoming' forget A
reject 'unknown node' add Failed Missing True Missing
test ! -e Nodes/Failed.lean
cmp before axon.tsv
./axon unlink E A
./axon forget E
reject 'cannot create' add E Duplicate False
./axon adopt E 'Reused'
mv Nodes/E.lean saved
reject 'missing' validate
mv saved Nodes/E.lean

printf '\ntheorem Nodes.B.proof : Nodes.A.Claim → Nodes.B.Claim := fun h => h\n' >> Nodes/B.lean
./axon check D | grep '0 proved · 1 reduced · 3 open'
reject 'unresolved obligations' closed D
./axon frontier D | grep '^Nodes/' | diff -u <(echo 'Nodes/A.lean  First premise') -
printf '\ntheorem Nodes.A.proof : Nodes.A.Claim := True.intro\n' >> Nodes/A.lean
./axon frontier D | grep '^Nodes/' | diff -u <(echo 'Nodes/C.lean  Second reduction') -
printf '\ntheorem Nodes.C.proof : Nodes.A.Claim → Nodes.C.Claim := fun h => h\n' >> Nodes/C.lean
printf '\ntheorem Nodes.D.proof : Nodes.B.Claim → Nodes.C.Claim → Nodes.D.Claim := fun h _ => h\n' >> Nodes/D.lean
./axon closed D | grep '4 proved · 0 reduced · 0 open'
./axon emit D > Audit.lean
echo 'example : Nodes.D.Claim := Nodes.D.certified' >> Audit.lean
lake env lean Audit.lean
./axon check | grep '4 proved · 0 reduced · 1 open'
./axon unlink D C
reject 'expected' check D
# Let Lean repair the stale graph, register a new node and keep a manual edge.
./axon link E A
cat > Nodes/F.lean <<'LEAN'
import Nodes.E
import Nodes.B
namespace Nodes.F
def Claim : Prop := True
def Plan : Prop := Nodes.E.Claim → Nodes.B.Claim → Claim
end Nodes.F
LEAN
cp axon.tsv before
reject 'graph differs' sync --check
cmp before axon.tsv
./axon sync
./axon sync --check
./axon order F | diff -u <(printf 'A\nE\nB\nF\n') -
./axon closed D
./axon check F | grep '2 proved · 0 reduced · 2 open'
# A proposed manual edge can conflict with a subsequently written Lean plan.
./axon unlink E A
reject 'cycle' link E F
./axon unlink F E
./axon link E F
cp axon.tsv before
reject 'cycle' sync
cmp before axon.tsv
printf 'Malformed\n' >> axon.tsv
reject 'tab-separated' validate

# The shared executable reads and writes only the selected proof project.
mkdir -p secondary/Nodes
touch secondary/axon.tsv
cp axon.tsv original
./axon --project secondary add Separate 'Separate root' True
./axon --project "$PWD/secondary" roots | diff -u <(echo 'Separate  Separate root') -
test -f secondary/Nodes/Separate.lean
test ! -f Nodes/Separate.lean
cmp original axon.tsv
echo 'CLI integration passed'
