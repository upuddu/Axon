# What Axon verifies

[Axon.lean](../Axon.lean) checks a dependency graph by constructing Lean theorems. A successful audit can still have open goals. The type of each generated theorem records exactly which pieces remain.

| State | Local theorem | Certificate |
| --- | --- | --- |
| `proved` | Present | Proves the node's claim with no graph assumptions |
| `reduced` | Present | Needs one or more missing proofs from below |
| `open` | Missing | Needs the local proof and any missing proofs from below |

## Node contract

For a node `X` with dependencies `A` and `B`, declare `def Claim : Prop` in the namespace `Nodes.X` inside `Nodes/X.lean`. Its optional theorem has the following signature.

```lean
theorem proof : Nodes.A.Claim → Nodes.B.Claim → Claim
```

A leaf's signature is simply `theorem proof : Claim`. Leave the entire theorem out to represent an open goal. A placeholder such as `sorry` would fail the audit.

Axon checks module ownership and declaration kinds. Claims must be safe definitions. Neither declaration can have universe parameters. The theorem's explicit arguments must match the ordered list of dependency claim constants. Axon compares these before unfolding definitions, so swapping two claims that both reduce to `True` still fails.

## From edges to a theorem

The auditor processes dependencies first. It applies each node's proof to the certificates of its children. Each missing proof becomes a parameter, and a shared gap is passed only once, in first encounter order.

For example, suppose `B` depends on `A`, both lack proofs, and `C` has a proof from `A` and `B`. The resulting certificate has this type.

```lean
Nodes.C.certified :
  Nodes.A.Claim → (Nodes.A.Claim → Nodes.B.Claim) → Nodes.C.Claim
```

The second premise asks for the missing reduction at `B`. The first premise supplies `A` to both branches. The status of `C` is `reduced` until both gaps close.

Axon submits each generated theorem to the Lean kernel synchronously. It uses [`Lean.collectAxioms`](https://github.com/leanprover/lean4/blob/v4.33.1/src/Lean/Util/CollectAxioms.lean) on the claim, any local proof, and the composed certificate. Only `propext`, `Quot.sound`, and `Classical.choice` are allowed. The checker reports all statuses after the last certificate passes.

## Inspect a certificate

After the README example, generate an audit file and ask Lean to print the type and assumptions of the composed theorem.

```sh
./axon check Reflexive
./axon emit Reflexive > Audit.lean
echo '#check Nodes.Reflexive.certified' >> Audit.lean
echo '#print axioms Nodes.Reflexive.certified' >> Audit.lean
lake env lean Audit.lean
```

The declaration named `certified` lives in the auditing file. Importing the nodes alone gives you their claims and local proofs.

Run [`tests/checker.sh`](../tests/checker.sh) to exercise open, reduced, and closed certificates plus invalid cases with just the pinned Lean toolchain.

## Scope of the guarantee

A certificate establishes the Lean statement under the displayed premises. Choosing an accurate formalization and connecting it to a paper remain mathematical review tasks. An arrow expresses sufficiency. A theorem can ignore an argument or use auxiliary library facts, so the declared graph need not be minimal or exhaustively list all library references.

As with any Lean build, use trusted toolchains, dependencies, and source files. Lean projects can execute code during compilation. The audit inspects reachable declarations in the imported environment and trusts the compiled modules.
