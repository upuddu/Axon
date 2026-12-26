import Lean

/-! Inspect node declarations and build a kernel-checked certificate for every subtree. -/

namespace Axon
open Lean Meta

private def claim (node : Name) : Expr := mkConst (node ++ `Claim)

private def checkAxioms (decl : Name) : MetaM Unit := do
  for ax in ← collectAxioms decl do
    unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
      throwError "{decl} depends on forbidden axiom {ax}"

private def checkOrigin (node decl : Name) : MetaM Unit := do
  unless (← findModuleOf? decl) == some node do
    throwError "{decl} must be declared in module {node}"
  unless (← getConstInfo decl).levelParams.isEmpty do
    throwError "{decl} must have no universe parameters"
  checkAxioms decl

private def validID (id : String) : Bool :=
  !id.isEmpty && id.length ≤ 100 && id.front.isUpper && id.toList.all Char.isAlphanum

private def readProp (node decl : Name) : MetaM Expr := do
  let .defnInfo d ← getConstInfo decl
    | throwError "{decl} must be a definition of type Prop"
  unless d.type.consumeMData.isProp && d.safety == .safe do
    throwError "{decl} must be a safe definition of type Prop"
  checkOrigin node decl
  return d.value

/-- Read the elaborated arrow chain without unfolding claims. Two distinct
nodes can represent definitionally equal propositions. -/
private def dependencies (node decl : Name) (signature : Expr) : MetaM (List Name) := do
  let mut body := signature.consumeMData
  let mut deps := #[]
  while let .forallE _ domain rest bi := body do
    let .const (.str (.str root id) "Claim") [] := domain.consumeMData
      | throwError "{decl}: expected a node claim as premise, got {domain}"
    unless bi == .default && root == `Nodes && validID id do
      throwError "{decl}: expected an explicit premise of the form Nodes.X.Claim, got {domain}"
    let dep := Name.str root id
    if dep == node then throwError "self dependency in {decl}"
    if deps.contains dep then throwError "duplicate dependency {dep} in {decl}"
    deps := deps.push dep
    body := rest.consumeMData
  unless body == claim node do
    throwError "{decl}: expected a signature ending in {claim node}, got {signature}"
  return deps.toList

private structure Signature where
  hasProof : Bool
  /-- No signature leaves dependency selection to the graph in audit mode. -/
  deps? : Option (List Name)

private def inspectNode (node : Name) : MetaM Signature := do
  discard <| readProp node (node ++ `Claim)
  let plan := node ++ `Plan
  let p := node ++ `proof
  let mut planned := none
  if (← getEnv).contains plan then
    planned := some (← dependencies node plan (← readProp node plan))
  unless (← getEnv).contains p do return ⟨false, planned⟩
  let .thmInfo t ← getConstInfo p
    | throwError "{p} must be a theorem"
  checkOrigin node p
  let deps ← dependencies node p t.type
  if let some expected := planned then
    unless deps == expected do
      throwError "{p} disagrees with {plan}, expected {expected}, got {deps}"
  return ⟨true, some deps⟩

/-- Infer edges from imported Lean declarations. Files without a Claim are
support modules. Emit the complete result only once every signature checks. -/
def discover (ids : List String) : MetaM Unit := do
  let mut seen : NameSet := {}
  let mut lines := #[]
  for id in ids do
    let node := Name.str `Nodes id
    unless (← getEnv).contains (node ++ `Claim) do continue
    unless validID id do throwError "invalid node ID {id}"
    if seen.contains node then throwError "duplicate node {node}"
    seen := seen.insert node
    let sig ← inspectNode node
    let deps := sig.deps?.getD []
    for dep in deps do
      unless seen.contains dep do discard <| readProp dep (dep ++ `Claim)
    let kind := if sig.hasProof then "proof" else if sig.deps?.isSome then "plan" else "open"
    lines := lines.push (String.intercalate " " (["AXON_NODE", id, kind] ++ deps.map Name.getString!))
  for line in lines do IO.println line

private structure Certificate where
  node : Name
  /-- Missing local proofs, in order of first encounter. -/
  premises : Array (Name × Expr)

private def compose (node : Name) (deps : Array Certificate) (hasProof : Bool) :
    MetaM Certificate := do
  let p := node ++ `proof
  let c := node ++ `certified
  let goal := claim node
  let mut seen : NameSet := {}
  let mut premises := #[]
  for dep in deps do
    for (name, type) in dep.premises do
      unless seen.contains name do
        seen := seen.insert name
        premises := premises.push (name, type)
  unless hasProof do
    -- An open internal node owes the whole reduction, not merely its conclusion.
    let type ← mkArrowN (deps.map fun dep => claim dep.node) goal
    premises := premises.push (p, type)
  withLocalDeclsDND premises fun xs => do
    let mut args : NameMap Expr := {}
    for (name, _) in premises, x in xs do
      args := args.insert name x
    let premise (name : Name) : MetaM Expr := do
      let some x := args.find? name | throwError "missing premise {name} for {c}"
      return x
    let mut body ← if hasProof then pure (mkConst p) else premise p
    for dep in deps do
      let inputs ← dep.premises.mapM fun (name, _) => premise name
      body := mkApp body (mkAppN (mkConst (dep.node ++ `certified)) inputs)
    let type ← mkForallFVars xs goal
    let value ← mkLambdaFVars xs body
    addDecl (.thmDecl { name := c, type, value, levelParams := [] })
  checkAxioms c
  return ⟨node, premises⟩

/-- Audit a dependency-first list of node IDs and their ordered prerequisites.
Report only after all certificates have passed synchronous kernel checking. -/
def audit (graph : List (String × List String)) : MetaM Unit :=
  withOptions (fun opts => (opts.setBool `Elab.async false).setBool `debug.skipKernelTC false) do
    let mut done : NameMap Certificate := {}
    let mut lines := #[]
    for (id, ids) in graph do
      let node := Name.str `Nodes id
      if done.contains node then throwError "duplicate node {node}"
      let names := ids.map (Name.str `Nodes)
      if names.eraseDups.length != names.length then throwError "duplicate dependency for {node}"
      let deps ← names.toArray.mapM fun name => do
        let some dep := done.find? name
          | throwError "{node} requires {name} earlier in the graph"
        return dep
      let sig ← inspectNode node
      if let some actual := sig.deps? then
        unless actual == names do
          throwError "{node} signature disagrees with graph, expected {names}, got {actual}"
      let hasProof := sig.hasProof
      let cert ← compose node deps hasProof
      done := done.insert node cert
      let state := if !hasProof then "open" else if cert.premises.isEmpty then "proved" else "reduced"
      lines := lines.push s!"AXON {id} {state}"
    for line in lines do IO.println line

end Axon
