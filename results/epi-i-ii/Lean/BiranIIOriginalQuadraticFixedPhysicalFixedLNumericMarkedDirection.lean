import BiranIIOriginalPhysicalQuadraticSelectedFamilyProperFlatFromAffineMarks
import BiranIINativeOriginalGeometricMarkedNefSpecializationMarkedDirection
import Lean.Elab.Command

/-! The fixed physical packet receiver opens the exact checked quadratic
proper-flat native witness schema as rigid variables,
retaining exact original Cartier inputs and the same chosen formal lift
with actual closed residue and generic parameter as rigid arguments. These
inputs are supplied by the strict native Cartier and principal AI producers;
this receiver proves the actual native marked nef and strict refinements. -/
namespace BiranII.OriginalQuadraticFixedPhysicalFixedLNumeric
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeRealPicardCurveReadback
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w w'

/-- Only a typed extra-input telescope for the raw actual theorem
assembler. Its terminal proposition is never used as a proof. -/
private def numericExtra (k : Type u) [Field k] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∀ [IsAlgClosed k] [IsIntegral Y] [SmoothOfRelativeDimension 2 π]
    (_hProjective : let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩; Y.IsProjectiveOver k),
    IsProper π

end

open Lean Lean.Meta Lean.Elab Lean.Elab.Command

private def findRaw? (xs : Array Expr) (n : Name) : MetaM (Option Expr) := do
  for x in xs.reverse do
    let d ← x.fvarId!.getDecl
    let m := d.userName.eraseMacroScopes
    if m == n || m == Name.mkSimple ("_" ++ n.toString) ||
      n == Name.mkSimple ("_" ++ m.toString) then return some x
  return none

private def getRaw (xs : Array Expr) (n : Name) : MetaM Expr := do
  match ← findRaw? xs n with
  | some x => pure x
  | none => throwError "Original numeric actual raw operand missing: {n}"

private def kernelCheckRaw (e : Expr) : MetaM Unit := do
  match Lean.Kernel.check (← getEnv) (← getLCtx) e with
  | .ok _ => pure ()
  | .error ex => throwError "Actual numeric kernel precheck: {ex.toMessageData (← getOptions)}"

private def rawAnd (t p : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  let t ← whnf t
  unless t.getAppFn.isConstOf ``And do throwError "Expected exact original physical conjunction"
  let a := t.getAppArgs
  let l := a[0]!
  let r := a[1]!
  return (l,r,mkAppN (mkConst ``And.left) #[l,r,p],mkAppN (mkConst ``And.right) #[l,r,p])

private def rawLeft (pf : Expr) : MetaM Expr := do
  let (_,_,l,_) ← rawAnd (← inferType pf) pf
  return l

private def rawRight (pf : Expr) : MetaM Expr := do
  let (_,_,_,r) ← rawAnd (← inferType pf) pf
  return r

private abbrev RawResult := Expr × Expr

private def physicalNames : Array Name :=
  #[`hProper,`hEt,`hRead,`hEtCommon,`hRegT,`hβr,`hr,`hM,`hAxes,
    `he,`hGoodD,`hδ,`hCover,`hOverlap,`hEach,`hEtBase,`hPointE,`hGood,
    `hα,`hPoint,`hOpen,`hFlat,`hGproper,`hFproper,`hGflat,`hTflat,`hrZ]

private def witnessName (n : Name) : Name :=
  match n.eraseMacroScopes with
  | `_hForeign => `hForeign
  | `_hED => `hED
  | m => m

/-- Open the *actual* checked properflat witness schema, without reducing
    any chosen witnesses.  These exact native inputs are proved by the
    properflat theorem; a separate fixed-schema caller supplies them. -/
private partial def openSelectedPhysical (ty : Expr) (xs : Array Expr)
    (j nw : Nat) (k : Array Expr → MetaM RawResult) : MetaM RawResult := do
  match ty.consumeMData with
  | .letE n t v b nd =>
    withLetDecl n t v (fun x => openSelectedPhysical (b.instantiate1 x) (xs.push x) j nw k) (nondep := nd)
  | .forallE .. =>
    unless j == physicalNames.size && nw == 14 do
      throwError "Unexpected actual properflat physical packet endpoint: {j} fields/{nw} witnesses"
    withLocalDecl `hAll .default ty fun x => k (xs.push x)
  | t =>
    if t.getAppFn.isConstOf ``Exists then
      let a := t.getAppArgs
      let .lam n dom body _ := a[1]!.consumeMData | throwError "Actual properflat existential binder missing"
      withLocalDecl (witnessName n) .default dom fun x =>
        openSelectedPhysical (body.instantiate1 x) (xs.push x) j (nw+1) k
    else if t.getAppFn.isConstOf ``And then
      unless j < physicalNames.size do throwError "Extra unknown actual physical conjunction"
      let a := t.getAppArgs
      withLocalDecl physicalNames[j]! .default a[0]! fun x =>
        openSelectedPhysical a[1]! (xs.push x) (j+1) nw k
    else throwError "Actual properflat physical packet not an existential/conjunction/terminal"

private def actualGraphs (ctx : Array Expr) (ty : Expr) (both : Bool) : MetaM Expr := do
  forallTelescopeReducing ty fun as res => do
    unless as.size == 1 do throwError "Expected original one-label graph predicate"
    let hEach ← getRaw ctx `hEach
    let hEx ← rawLeft (mkApp hEach as[0]!)
    let φ ← mkAppM ``Classical.choose #[hEx]
    let hφ ← mkAppM ``Classical.choose_spec #[hEx]
    let r ← rawRight hφ
    let hJ ← rawLeft r
    let h := if both then none else some hJ
    let h ← match h with
      | some z => pure z
      | none => do
        let rr ← rawRight r
        let rrr ← rawRight rr
        let hEt ← rawLeft rrr
        mkAppM ``And.intro #[hJ,hEt]
    let res ← whnf res
    unless res.getAppFn.isConstOf ``Exists do throwError "Expected exact native graph existential"
    let a := res.getAppArgs
    let pf := mkAppN (mkConst ``Exists.intro res.getAppFn.constLevels!) #[a[0]!,a[1]!,φ,h]
    mkLambdaFVars as pf

private def actualRegularCut (ctx : Array Expr) (ty : Expr) (cut : Bool) : MetaM Expr := do
  forallTelescope ty fun as _ => do
    let hEach ← getRaw ctx `hEach
    let r ← rawRight (mkApp hEach as[0]!)
    if cut then
      unless as.size == 1 do throwError "Expected native cut per label"
      mkLambdaFVars as (← rawRight r)
    else
      unless as.size == 2 do throwError "Expected native regularity per label and degree"
      mkLambdaFVars as (mkApp (← rawLeft r) as[1]!)

private def remapNumericArg (ctx : Array Expr) (n : Name) (ty : Expr)
    (bi : BinderInfo) : MetaM Expr := do
  let n := witnessName n
  if bi.isInstImplicit then
    if n == `hCoord then getRaw ctx `hCoord else synthInstance ty
  else match n with
    | `R => inferType (← getRaw ctx `t)
    | `r => mkAppM ``CommRingCat.Hom.hom #[← getRaw ctx `r]
    | `V => getRaw ctx `V'
    | `hOther => getRaw ctx `hForeign
    | `_hOther => getRaw ctx `hForeign
    | `hGraphs | `_hGraphs => actualGraphs ctx ty true
    | `hReg | `_hReg => actualRegularCut ctx ty false
    | `hCut | `_hCut => actualRegularCut ctx ty true
    | `hEtale => getRaw ctx `hEtBase
    | `hs => getRaw ctx `hPointE
    | `hEta => getRaw ctx `hCoord
    | `hY => getRaw ctx `hProjective
    | _ => getRaw ctx n

private def rigidActualInput (n : Name) : Bool :=
  [`hV,`_hV,`hH,`_hH,`l,`hl,`_hl].contains n

private partial def fixedNumericTail (fn ty : Expr) (args ctx tail : Array Expr) : MetaM RawResult := do
  match ty.consumeMData with
  | .forallE n dom body bi =>
    if n.eraseMacroScopes == `C then
      return (← mkForallFVars (ctx ++ tail) ty (usedLetOnly := true) (generalizeNondepLet := false),
        ← mkLambdaFVars (ctx ++ tail) (mkAppN fn args) (usedLetOnly := true) (generalizeNondepLet := false))
    else
      -- Keep the exact original hlGeneric as a rigid argument: the outer
      -- caller supplies the very same l and actual parameter from the
      -- checked principal AI producer.
      withLocalDecl n bi dom fun x =>
        fixedNumericTail fn (body.instantiate1 x) (args.push x) ctx (tail.push x)
  | .letE n t v body nd =>
    withLetDecl n t v (fun x =>
      fixedNumericTail fn (body.instantiate1 x) args ctx (tail.push x)) (nondep := nd)
  | _ => throwError "Actual original marked numerical curve tail not found"

private partial def fixedNumericPrefix (fn ty : Expr) (args ctx : Array Expr) : MetaM RawResult := do
  match ty.consumeMData with
  | .forallE n dom body bi =>
    if n.eraseMacroScopes == `Kη then fixedNumericTail fn ty args ctx #[]
    else if rigidActualInput n.eraseMacroScopes then
      -- These are EXACT already-proved Cartier inputs and the actual
      -- chosen principal branch l and its closed residue.
      withLocalDecl n bi dom fun x =>
        fixedNumericPrefix fn (body.instantiate1 x) (args.push x) (ctx.push x)
    else
      let x ← remapNumericArg ctx n.eraseMacroScopes dom bi
      fixedNumericPrefix fn (body.instantiate1 x) (args.push x) ctx
  | .letE _ _ v body _ => fixedNumericPrefix fn (body.instantiate1 v) args ctx
  | _ => throwError "Actual original marked numerical field tail not found"

private def bindRigidFinite (numeric numericTy : Expr) (ctx : Array Expr) : MetaM RawResult := do
  let ι ← getRaw ctx `ι
  let dir ← getRaw ctx `dir
  let .forallE _ sigmaTy _ _ := (← whnf (← inferType dir)).consumeMData
    | throwError "Actual original marked direction domain missing"
  let ft ← mkAppOptM ``Fintype.ofFinite #[some ι,none]
  let fs ← mkAppOptM ``Fintype.ofFinite #[some sigmaTy,none]
  let ftTy ← inferType ft
  let fsTy ← inferType fs
  withLetDecl `actualFiniteCenters ftTy ft fun fti =>
    withLetDecl `actualFiniteMarks fsTy fs fun fts => do
      let out ← fixedNumericPrefix numeric numericTy #[] (ctx ++ #[fti,fts])
      return out

private partial def openNumericExtra (ty : Expr) (ctx : Array Expr)
    (k : Array Expr → MetaM RawResult) : MetaM RawResult := do
  match ty.consumeMData with
  | .forallE n dom b bi =>
    withLocalDecl n bi dom fun x => openNumericExtra (b.instantiate1 x) (ctx.push x) k
  | .letE n t v b nd =>
    withLetDecl n t v (fun x => openNumericExtra (b.instantiate1 x) (ctx.push x) k) (nondep := nd)
  | _ => k ctx

private partial def actualFixedPacketPrefix (ty : Expr) (ctx : Array Expr)
    (numeric numericTy : Expr) : MetaM RawResult := do
  match ty.consumeMData with
  | .forallE n dom body bi =>
    withLocalDecl n bi dom fun x =>
      actualFixedPacketPrefix (body.instantiate1 x) (ctx.push x) numeric numericTy
  | .letE n t v body nd =>
    withLetDecl n t v (fun x =>
      actualFixedPacketPrefix (body.instantiate1 x) (ctx.push x) numeric numericTy)
      (nondep := nd)
  | t => do
    let hProperY ← getRaw ctx `hY
    withLetDecl `actualProperY (← inferType hProperY) hProperY fun hPY => do
      let ctx := ctx.push hPY
      let extra ← mkAppM ``numericExtra #[← getRaw ctx `k,← getRaw ctx `π]
      openNumericExtra (← whnf extra) ctx fun all =>
        openSelectedPhysical t all 0 0 fun fixed =>
          bindRigidFinite numeric numericTy fixed

set_option maxRecDepth 4096 in
run_cmd do
  let f ← getConstInfo ``BiranII.OriginalPhysicalQuadraticSelectedFamilyProperFlatFromAffineMarks.actual_original_physical_quadratic_selected_family_proper_flat_from_affine_marks
  let n ← getConstInfo ``BiranII.NativeOriginalGeometricMarkedNefSpecialization.actual_native_original_geometric_marked_nef_specialization_with_direction
  let levels := f.levelParams
  unless n.levelParams.all levels.contains do
    throwError "Actual original numeric donors have differing universe parameters"
  let nc := mkConst n.name (n.levelParams.map Level.param)
  let (ty,proof) ← liftTermElabM <| actualFixedPacketPrefix f.type #[] nc n.type
  unless !ty.hasFVar && !ty.hasLooseBVars && !ty.hasMVar &&
      !proof.hasFVar && !proof.hasLooseBVars && !proof.hasMVar do
    throwError "Actual numeric genuine chosen family not closed"
  liftTermElabM <| do
    kernelCheckRaw ty
    kernelCheckRaw proof
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalQuadraticFixedPhysicalFixedLNumeric.actual_original_quadratic_fixed_physical_fixed_l_numeric_with_direction
    levelParams := levels, type := ty, value := proof })

end BiranII.OriginalQuadraticFixedPhysicalFixedLNumeric
