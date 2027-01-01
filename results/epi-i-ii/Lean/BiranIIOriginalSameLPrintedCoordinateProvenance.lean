import BiranIIOriginalSameLExplicitCentralBranchMarkedDirection
import Lean.Meta.Tactic.Simp

/-! Actual printed q-coordinate readback on the same physical chosen
branch. Keep the branch as its original bound value; rewrite only the
proved raw residue-coordinate identity using the proved actual
residue equality for every original registered label. -/
namespace BiranII.OriginalSameLPrintedCoordinateProvenance
open Lean Lean.Meta Lean.Elab Lean.Elab.Command
set_option autoImplicit false

private def actualNamed (xs : Array Expr) (key : Name) : MetaM Expr := do
  for x in xs.reverse do
    if (← x.fvarId!.getDecl).userName.eraseMacroScopes == key then return x
  throwError "Actual original coordinate readback binder missing: {key}"

-- Use the already proved equality of entire residue functions, without
-- rewriting dependent existential types one congruence at a time.
-- The literal old all-label theorem supplies the equality of functions.
private def actualResidueFunctionEq (rd dir : Expr) :
    MetaM (Expr × Expr × Expr × Nat) := do
  let .forallE _ sigmaRaw eqBody _ := (← inferType rd).consumeMData
    | throwError "Actual prescribed residue is not an all-mark theorem"
  let sigmaTy ← whnf sigmaRaw
  unless sigmaTy.getAppFn.isConstOf ``Sigma && sigmaTy.getAppArgs.size == 2 do
    throwError "Actual original residue label is not the dependent mark pair"
  withLocalDecl `label .default sigmaRaw fun label => do
    let atom := (eqBody.instantiate1 label).consumeMData
    let ar := atom.getAppArgs
    unless atom.getAppFn.isConstOf ``Eq && ar.size == 3 do
      throwError "Actual residue endpoint is not its raw equality"
    unless ar[1]!.getAppFn.isConstOf
        ``BiranII.OriginalEntryCanonicalMarkedDirection.originalEntryResidueDirection &&
        ar[2]! == mkApp dir label do
      throwError "Actual residue proof is not the prescribed original direction function"
    let u ← getLevel sigmaRaw
    let v ← getLevel ar[0]!
    let fam ← mkLambdaFVars #[label] ar[0]!
    let old ← mkLambdaFVars #[label] ar[1]!
    let hFun := mkAppN (mkConst ``funext [u,v]) #[sigmaRaw,fam,old,dir,rd]
    return (sigmaTy,old,hFun,ar[1]!.getAppNumArgs)

-- Follow only the logical spine of the proposition. In particular,
-- do not descend into the proofs, types of witnesses, values of lets,
-- or arguments of the chosen branch family. Those indices can themselves
-- contain raw residue maps. They are fixed by the donor construction.
private partial def inPrintedCoordinate (f : Expr → Expr) (e : Expr) : Expr := Id.run do
  let go := inPrintedCoordinate f
  match e with
  | .forallE n d b i => return .forallE n d (go b) i
  | .lam n d b i => return .lam n d (go b) i
  | .letE n d v b a => return .letE n d v (go b) a
  | .mdata m b => return .mdata m (go b)
  | .app l r =>
    if e.isAppOfArity ``And 2 then
      return mkApp2 e.getAppFn (go l.appArg!) (go r)
    if e.isAppOfArity ``Exists 2 then return mkApp l (go r)
    if e.getAppFn.isLambda then return mkApp (go l) r
    if e.isAppOfArity ``Eq 3 then
      let rhs := r.consumeMData
      if rhs.isAppOf ``CategoryTheory.CategoryStruct.comp &&
          rhs.appArg!.consumeMData.isAppOf ``EPIPaperI.CriticalProjectiveX0WeightFrame.xZeroParameterization then
        return mkApp l (f r)
    return e
  | _ => return e

/-- The exact original chosen branch remains a local let. Factor only
the residue coordinate input of its native provenance into a function
argument. The kernel verifies that applying this context to the old
residue function is precisely the original proposition, and that
applying it to dir gives the raw printed proposition. No new choice,
witness, marking, or geometry, and no simp over the full raw type. -/
def actualPrintedProvenance (rd branch raw dir : Expr) : MetaM (Expr × Expr) := do
  unless branch.isFVar && dir.isFVar do
    throwError "Actual original branch/dir must be the bound native expressions"
  let .some branchValue := (← branch.fvarId!.getDecl).value? (allowNondep := true)
    | throwError "Actual original branch is not its chosen let witness"
  let rawTy ← whnf (← inferType raw)
  let markTy := rawTy.replace fun e =>
    if e == branchValue then some branch else none
  unless (Lean.collectFVars {} markTy).fvarSet.contains branch.fvarId! do
    throwError "Actual coordinate proposition does not retain the same chosen branch"
  let (sigmaTy,old,hFun,arity) ← actualResidueFunctionEq rd dir
  unless 6 ≤ arity do
    throwError "Actual residue direction application has unexpected arity"
  let sa := sigmaTy.getAppArgs
  let dirTy ← inferType dir
  let u ← getLevel dirTy
  withLocalDecl `actualDirectionFunction .default dirTy fun q => do
    -- In the actual stage7 source the last six arguments are
    -- i, t, r, (M i a), (coord i), (hKer i). Preserve all the original
    -- surrounding expression/binders, extracting only that same (i,a).
    -- If this actual raw expression is not present, fail; never guess a
    -- different label. The single Eq.mp below checks every replacement.
    let readback (rhs : Expr) := rhs.replace fun e =>
      if e.getAppFn.isConstOf
          ``BiranII.OriginalEntryCanonicalMarkedDirection.originalEntryResidueDirection &&
          e.getAppNumArgs == arity then
        let as := e.getAppArgs
        let i := as[arity-6]!
        match as[arity-3]!.consumeMData with
        | .app (.app _ i') a =>
          if i'.consumeMData == i.consumeMData then
            let lab := mkAppN (mkConst ``Sigma.mk sigmaTy.getAppFn.constLevels!)
              #[sa[0]!,sa[1]!,i,a]
            some (mkApp q lab)
          else none
        | _ => none
      else none
    let body := inPrintedCoordinate readback markTy
    unless body.getAppArgs[0]! == markTy.getAppArgs[0]! do
      throwError "The unchanged old component differs"
    unless (Lean.collectFVars {} body).fvarSet.contains q.fvarId! do
      throwError "Actual raw residue application/label shape did not match"
    let context ← mkLambdaFVars #[q] body
    let t := body.replaceFVar q dir
    unless (Lean.collectFVars {} t).fvarSet.contains branch.fvarId! && (Lean.collectFVars {} t).fvarSet.contains dir.fvarId! do
      throwError "Actual printed mark lost its chosen branch or prescribed direction"
    let used := t.getUsedConstants
    -- Check the particular coordinate leaf, not unrelated indices.
    let reverse := inPrintedCoordinate (fun rhs => rhs.replace fun x =>
      if x == dir then some q else none) t
    unless reverse == body && reverse != t do
      throwError "The printed coordinate does not use the prescribed direction"
    unless used.contains ``EPIPaperI.CriticalProjectiveX0WeightFrame.xZeroParameterization &&
        used.contains ``MvPolynomial.eval do
      throwError "Actual printed axis point expression missing"
    -- congrArg's result type is Prop : Sort 1. Eq.mp transports
    -- propositions (Sort 0). Supply all arguments explicitly, avoiding
    -- large meta-level unification of inferred motive endpoints.
    let eq := mkAppN (mkConst ``congrArg [u,.succ .zero])
      #[dirTy,mkSort .zero,old,dir,context,hFun]
    let proof ← instantiateMVars (mkAppN (mkConst ``Eq.mp [.zero])
      #[markTy,t,eq,raw])
    -- The closed declaration is checked by the kernel through addDecl.
    -- Avoid two extra kernel traversals with the open local context.
    return (t,proof)

private def originalPrintedProof (xs : Array Expr) : MetaM (Expr × Expr) := do
  let (t,proof) ← actualPrintedProvenance
    (← actualNamed xs `actualPrescribedResidue) (← actualNamed xs `actualSourceBranch)
    (← actualNamed xs `actualSourceProvenance) (← actualNamed xs `dir)
  return (← mkForallFVars xs t (usedLetOnly := false) (generalizeNondepLet := false),
    ← mkLambdaFVars xs proof (usedLetOnly := false) (generalizeNondepLet := false))

private partial def originalPrintedNumeric (t : Expr) (xs : Array Expr) : MetaM (Expr × Expr) := do
  match t.consumeMData with
  | .forallE n dom body bi =>
    if n.eraseMacroScopes == `D₀ then originalPrintedProof xs
    else withLocalDecl n bi dom fun x =>
      originalPrintedNumeric (body.instantiate1 x) (xs.push x)
  | .letE n dom v body nd =>
    withLetDecl n dom v
      (fun x => originalPrintedNumeric (body.instantiate1 x) (xs.push x)) (nondep := nd)
  | _ => throwError "Actual printed coordinate theorem not before arbitrary real weights"

private partial def originalPrintedOuter (t : Expr) (xs : Array Expr) : MetaM (Expr × Expr) := do
  match t.consumeMData with
  | .forallE n dom body bi =>
    withLocalDecl n bi dom fun x =>
      originalPrintedOuter (body.instantiate1 x) (xs.push x)
  | .letE n dom v body nd =>
    withLetDecl n dom v
      (fun x => originalPrintedOuter (body.instantiate1 x) (xs.push x)) (nondep := nd)
  | x =>
    unless x.getAppFn.isConstOf ``And do
      throwError "Actual original AI/numeric conjunction missing"
    originalPrintedNumeric x.getAppArgs[1]! xs

def explicitPrintedCoordinateType (donor : Name) : MetaM (List Name × Expr × Expr) := do
  let d ← getConstInfo donor
  let (t,p) ← originalPrintedOuter d.type #[]
  let t ← instantiateMVars t
  let p ← instantiateMVars p
  unless !t.hasFVar && !t.hasLooseBVars && !t.hasMVar &&
      !p.hasFVar && !p.hasLooseBVars && !p.hasMVar do
    throwError "Actual original printed mark coordinate proof not closed"
  return (d.levelParams,t,p)

set_option maxRecDepth 4096 in
run_cmd do
  let (ls,t,p) ← liftTermElabM <| explicitPrintedCoordinateType
    ``BiranII.OriginalSameLExplicitCentralBranch.actual_original_same_l_explicit_central_branch_with_direction
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalSameLPrintedCoordinateProvenance.actual_original_same_l_printed_coordinate_provenance
    levelParams := ls, type := t, value := p })

end BiranII.OriginalSameLPrintedCoordinateProvenance
