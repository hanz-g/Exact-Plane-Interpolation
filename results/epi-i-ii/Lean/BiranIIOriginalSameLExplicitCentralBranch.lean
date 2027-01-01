import BiranIIOriginalQuadraticActualNumericFamily
import Lean.Elab.Command

/-! Expose the central branch of the fixed family before choosing real classes. The same
geometric witnesses, curve tests and numerical hypotheses apply. -/
namespace BiranII.OriginalSameLExplicitCentralBranch
open Lean Lean.Meta Lean.Elab Lean.Elab.Command
set_option autoImplicit false

private partial def stripLets (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ v b _ => stripLets (b.instantiate1 v)
  | x => x

private def projectionBase (e : Expr) (field : Name) (idx tail : Nat) : MetaM Expr := do
  let e := stripLets e
  let as := e.getAppArgs
  match e.getAppFn with
  | .proj st i base =>
    unless st == ``BiranII.NativeDncPrimeBranchSpecialization.NativeDncPrimeBranch &&
        i == idx && as.size == tail do
      throwError "Original central projection changed: {field}"
    return base
  | h =>
    unless h.isConstOf field && as.size > tail do
      throwError "Expected actual chosen branch projection: {field}"
    return as[as.size - tail - 1]!

-- Traverse the closed weight domains as raw binders: the genuine function
-- is independent of D₀,nV,nH and the test's label. Outer physical data
-- have already been opened as local declarations.
private partial def centralNefDomain (t : Expr) (count : Nat) : MetaM Expr := do
  match t.consumeMData with
  | .forallE _ dom body bi =>
    if !bi.isInstImplicit && count == 3 then return dom
    else centralNefDomain body (if bi.isInstImplicit then count else count+1)
  | .letE _ _ v b _ => centralNefDomain (b.instantiate1 v) count
  | _ => throwError "Original numerical tail missing its fourth central-nef binder"

private def exactBranch (t : Expr) : MetaM (Expr × Expr) := do
  let ht ← centralNefDomain t 0
  let .forallE _ _ body _ := stripLets ht
    | throwError "Original central hypothesis is not universally labelled"
  let body := stripLets body
  let as := body.getAppArgs
  unless body.getAppFn.isConstOf ``BiranII.NativeGeometricGenericMarkedModelNefDetectors.ActualNativeRealClosedCurveTest &&
      as.size == 6 do
    throwError "Original central hypothesis is not the actual native real curve test"
  let gr ← projectionBase as[3]! ``BiranII.NativeDncPrimeBranchSpecialization.NativeDncPrimeBranch.ground 1 0
  let cl ← projectionBase as[4]! ``BiranII.NativeDncPrimeBranchSpecialization.NativeDncPrimeBranch.classAt 3 3
  let .app branch (.bvar 0) := gr.consumeMData
    | throwError "Original ground branch does not have the actual raw label"
  let .app other (.bvar 0) := cl.consumeMData
    | throwError "Original classAt branch does not have the actual raw label"
  -- The inserted let is silently zeta-equal to the old theorem; no
  -- numerical assertion relies on syntactic or hashed branch equality.
  -- The actual later same-branch receiver checks both original predicates
  -- by the kernel. Require the original chosen-family witness shape here.
  let args := branch.getAppArgs
  unless branch.getAppFn.isConstOf ``Classical.choose && args.size == 3 &&
      other.getAppFn.isConstOf ``Classical.choose do
    throwError "Actual source branch is not the original chosen witness family"
  unless !branch.hasLooseBVars && !args[0]!.hasLooseBVars do
    throwError "Original branch witness depends on one of the unopened weights or a label"
  return (args[0]!,branch)

private partial def exposeNumeric (t : Expr) (ctx : Array Expr) : MetaM Expr := do
  match t.consumeMData with
  | .forallE n dom b bi =>
    if n.eraseMacroScopes == `D₀ then
      let (bt,b) ← exactBranch t
      unless !t.hasLooseBVars do throwError "Unexpected loose binder in the original numeric tail"
      -- t has no loose indices and neither the explicit value nor the
      -- carrier involves any of the unopened real classes. Keep t as-is,
      -- not a copy under an artificial real-weight choice.
      let out := Expr.letE `actualSourceBranch bt b t false
      mkForallFVars ctx out (usedLetOnly := false) (generalizeNondepLet := false)
    else withLocalDecl n bi dom fun x =>
      exposeNumeric (b.instantiate1 x) (ctx.push x)
  | .letE n dom v b nd =>
    withLetDecl n dom v
      (fun x => exposeNumeric (b.instantiate1 x) (ctx.push x)) (nondep := nd)
  | _ => throwError "Actual original source tail did not reach the arbitrary real classes"

private partial def exposeOuter (t : Expr) (ctx : Array Expr) : MetaM Expr := do
  match t.consumeMData with
  | .forallE n dom b bi =>
    withLocalDecl n bi dom fun x =>
      exposeOuter (b.instantiate1 x) (ctx.push x)
  | .letE n dom v b nd =>
    withLetDecl n dom v
      (fun x => exposeOuter (b.instantiate1 x) (ctx.push x)) (nondep := nd)
  | x =>
    unless x.getAppFn.isConstOf ``And do
      throwError "Actual original same-l AI/numeric conjunction not found"
    let as := x.getAppArgs
    let nt ← exposeNumeric as[1]! #[]
    mkForallFVars ctx (mkApp2 (mkConst ``And) as[0]! nt)
      (usedLetOnly := false) (generalizeNondepLet := false)

private partial def namedNumeric (e : Expr) : Bool :=
  match e.consumeMData with
  | .forallE _ _ b _ => namedNumeric b
  | .letE n _ _ b _ => n.eraseMacroScopes == `actualSourceBranch || namedNumeric b
  | _ => false

private partial def namedOuter (e : Expr) : Bool :=
  match e.consumeMData with
  | .forallE _ _ b _ => namedOuter b
  | .letE _ _ _ b _ => namedOuter b
  | x => x.getAppFn.isConstOf ``And && namedNumeric x.getAppArgs[1]!

/-- Expose the earlier same-l branch in the original donor theorem type.
The literal check invokes this on its own independently verified donor. -/
def exposedBranchType (donor : Name) : MetaM (List Name × Expr × Expr) := do
  let d ← getConstInfo donor
  let t ← exposeOuter d.type #[]
  unless namedOuter t && !t.hasFVar && !t.hasLooseBVars && !t.hasMVar do
    throwError "Actual explicit central branch was not retained before weights"
  let proof := mkConst d.name (d.levelParams.map Level.param)
  return (d.levelParams,t,proof)

set_option maxRecDepth 4096 in
run_cmd do
  let (ls,t,p) ← liftTermElabM <| exposedBranchType
    ``BiranII.OriginalQuadraticActualNumericFamily.actual_original_quadratic_actual_numeric_family
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalSameLExplicitCentralBranch.actual_original_same_l_explicit_central_branch
    levelParams := ls, type := t, value := p })

end BiranII.OriginalSameLExplicitCentralBranch
