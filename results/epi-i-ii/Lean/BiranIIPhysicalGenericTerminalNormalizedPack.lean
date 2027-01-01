import BiranIIPhysicalGenericTerminalLocalNumeric
import BiranIIPhysicalGenericTerminalGenericChart

/-! Use the already kernel-checked actual Numeric theorem's Expr telescope.
No original scheme or formal-branch syntax is elaborated again. All raw
original lets are kept as local lets before computing the literal suffix.
The numeric proof and original suffix type are produced independently. -/
namespace BiranII.PhysicalGenericTerminalNormalizedPack
open Lean Lean.Meta Lean.Elab Lean.Elab.Term Lean.Elab.Command
open BiranII.PhysicalGenericTerminalCuts BiranII.PhysicalGenericTerminalWitnessCuts
set_option autoImplicit false

private def numericName : Name :=
  ``BiranII.PhysicalGenericTerminalLocalNumeric.actual_physical_generic_terminal_local_numeric

private partial def withStoredNumericTelescope (t : Expr) (xs args : Array Expr)
    (k : Array Expr → Array Expr → Expr → MetaM (Expr × Expr)) :
    MetaM (Expr × Expr) := do
  match t.consumeMData with
  | .forallE n ty b bi =>
    withLocalDecl n bi ty fun x =>
      withStoredNumericTelescope (b.instantiate1 x) (xs.push x) (args.push x) k
  | .letE n ty v b _ =>
    withLetDecl n ty v fun x =>
      withStoredNumericTelescope (b.instantiate1 x) (xs.push x) args k
  | t => k xs args t

def withActualNumericTelescope
    (k : Array Expr → Array Expr → Expr → MetaM (Expr × Expr)) :
    MetaM (Expr × Expr) := do
  let n ← getConstInfo numericName
  withStoredNumericTelescope n.type #[] #[] k

private def normalizedLocalDecl (n : Name) : MetaM LocalDecl := do
  let some d := (← getLCtx).findFromUserName? n
    | throwError "Missing exact stored Numeric field {n}"
  pure d

def normalizedLocal (n : Name) : MetaM Expr := do
  pure (.fvar (← normalizedLocalDecl n).fvarId)

private def normalizedEqRhs (n : Name) : MetaM Expr := do
  let t := (← normalizedLocalDecl n).type.consumeMData
  unless t.getAppFn.isConstOf ``Eq do
    throwError "Stored actual field {n} is not an equality"
  pure t.getAppArgs[2]!

private def actualGenericSource : MetaM Expr := do
  let t := (← normalizedLocalDecl `eT).type.consumeMData
  unless t.getAppFn.isConstOf ``CategoryTheory.Iso do
    throwError "Stored actual formal scheme isomorphism changed"
  let a := t.getAppArgs
  unless a.size ≥ 2 do throwError "Missing actual formal scheme objects"
  pure a[a.size-2]!

private def normalizedWitnessAt (j : Nat) : MetaM (Option Expr) := do
  match j with
  | 0 => return some (← actualGenericSource)
  | 1 => return some (← normalizedLocal `eT)
  | 2 => return some (← normalizedEqRhs `hTground)
  | 3 => return some (← normalizedEqRhs `hTY)
  | 4 => return some (← normalizedLocal `mη)
  | 10 => return some (← normalizedLocal `Zk)
  | 11 => return some (← normalizedLocal `rZ)
  | 12 => return some (← normalizedLocal `Mcentral)
  | 13 => return some (← normalizedLocal `Isel)
  | 14 => return some (← normalizedLocal `Jsel)
  | 15 => return some (← normalizedLocal `Bsel)
  | 16 => return some (← normalizedLocal `rB)
  | 17 => return some (← normalizedLocal `Mlocal)
  | _ => return none

private partial def withNormalizedRawSuffix (t : Expr) (xs : Array Expr)
    (j stop : Nat) (k : Array Expr → Expr → MetaM (Expr × Expr)) :
    MetaM (Expr × Expr) := do
  if j == stop then return ← k xs t
  match t.consumeMData with
  | .letE n ty v b _ =>
    withLetDecl (Name.str `rawOriginalTerminal n.eraseMacroScopes.toString) ty v fun x =>
      withNormalizedRawSuffix (b.instantiate1 x) (xs.push x) j stop k
  | t =>
    let aa := t.getAppArgs
    if t.getAppFn.isConstOf ``Exists then
      let some x ← normalizedWitnessAt j | throwError "Unexpected exact raw witness {j}"
      let .lam _ _ b _ := aa[1]!.consumeMData
        | throwError "Expected raw original existential binder"
      withNormalizedRawSuffix (b.instantiate1 x) xs (j+1) stop k
    else if t.getAppFn.isConstOf ``And then
      withNormalizedRawSuffix aa[1]! xs (j+1) stop k
    else throwError "Unexpected original raw suffix {j}"

def withNormalizedOriginalSuffix (start : Nat)
    (k : Array Expr → Array Expr → Expr → MetaM (Expr × Expr)) :
    MetaM (Expr × Expr) := do
  let .defnInfo d ← getConstInfo terminalSchema | throwError "Missing exact raw terminal schema"
  let n ← getConstInfo numericName
  unless d.levelParams == n.levelParams do throwError "Exact actual terminal universes changed"
  let count ← forallTelescope d.type fun xs _ => pure xs.size
  withActualNumericTelescope fun ys args _ => do
    unless args.size ≥ count do throwError "Missing original terminal outer arguments"
    let t := d.value.beta (args.extract 0 count)
    withNormalizedRawSuffix t ys 0 start fun zs tail => k zs args tail

def normalizedApp (n : Name) (args : Array Expr) : CoreM Expr := do
  let c ← getConstInfo n
  pure (mkAppN (mkConst n (c.levelParams.map Level.param)) args)

def emitRawNormalizedTail (n : Name) : CommandElabM Unit := do
  let d ← getConstInfo numericName
  let (p,_) ← liftTermElabM <| withNormalizedOriginalSuffix 18 fun xs _ tail => do
    let p ← mkForallFVars xs tail (generalizeNondepLet := false)
    pure (p,mkSort Level.zero)
  liftCoreM <| addDecl (.defnDecl {
    name := n
    levelParams := d.levelParams
    type := mkSort Level.zero
    value := p
    hints := .abbrev
    safety := .safe })

def emitNumericTailProof (n : Name) : CommandElabM Unit := do
  let d ← getConstInfo numericName
  let (ty,proof) ← liftTermElabM <| withActualNumericTelescope fun xs args t => do
    unless t.consumeMData.getAppFn.isConstOf ``And do
      throwError "Stored actual Numeric endpoint is not its checked conjunction"
    let aa := t.consumeMData.getAppArgs
    let hk := (← normalizedLocalDecl `hKerFin)
    let p ← normalizedApp numericName args
    let hLocal := mkAppN (mkConst ``And.left) #[aa[0]!,aa[1]!,p]
    let hBest := mkAppN (mkConst ``And.right) #[aa[0]!,aa[1]!,p]
    let inner := mkAppN (mkConst ``And) #[hk.type,aa[1]!]
    let hin := mkAppN (mkConst ``And.intro) #[hk.type,aa[1]!, .fvar hk.fvarId,hBest]
    let target := mkAppN (mkConst ``And) #[aa[0]!,inner]
    let out := mkAppN (mkConst ``And.intro) #[aa[0]!,inner,hLocal,hin]
    let ty ← mkForallFVars xs target (generalizeNondepLet := false)
    let proof ← mkLambdaFVars xs out (generalizeNondepLet := false)
    pure (ty,proof)
  liftCoreM <| addDecl (.thmDecl {
    name := n
    levelParams := d.levelParams
    type := ty
    value := proof })

def emitExactNormalizedTail (n raw numericProof : Name) : CommandElabM Unit := do
  let .defnInfo d ← getConstInfo raw | throwError "Expected independently checked raw suffix proposition"
  let q ← getConstInfo numericProof
  unless d.levelParams == q.levelParams do throwError "Original numeric-tail universes changed"
  liftCoreM <| addDecl (.thmDecl {
    name := n
    levelParams := d.levelParams
    type := d.value
    value := mkConst numericProof (q.levelParams.map Level.param) })

end BiranII.PhysicalGenericTerminalNormalizedPack
