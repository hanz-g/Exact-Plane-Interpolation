import BiranIIOriginalQuadraticActualNumericFamilyMarkedDirection
import AuditBiranIIOriginalPhysicalQuadraticSelectedFamilyProperFlatFromAffineMarksLiteral
import BiranIIOriginalQuadraticFixedPhysicalPrincipalAILiteral
import BiranIIOriginalQuadraticFixedPhysicalCartierLiteral
import BiranIIOriginalQuadraticFixedPhysicalFixedLNumericMarkedDirection
import Lean.Elab.Command
import BiranIIOriginalQuadraticRosterResidueDirection

/-! The original proper-flat family is produced once. Its exact witness
positions feed the independently verified principal-branch AI producer,
original marked Cartier proof pair, and fixed-l numerical specialization.
One actual chosen l, with the actual closed residue and generic parameter,
is used in both the AI and all-curve geometric numerical conclusion.
No separate physical witness choices or added original geometric premise. -/
namespace BiranII.OriginalQuadraticActualNumericFamily.Literal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w w'

private def numericExtra (k : Type u) [Field k] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (CommRingCat.of k)) {ι : Type w} {Marks : ι → Type w'}
    (dir drift : (Σ i, Marks i) → Fin 2 → k) : Prop :=
  ∀ (k₀ : Type u) [Field k₀] [Algebra k₀ k] [IsAlgClosed k] [IsIntegral Y]
    [SmoothOfRelativeDimension 2 π]
    (_hProjective : let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩; Y.IsProjectiveOver k)
    (dir₀ : (Σ i, Marks i) × Fin 2 → k₀)
    (_hDirRead : ∀ (a : Σ i, Marks i) (j : Fin 2),
      dir a j = algebraMap k₀ k (dir₀ (a,j)))
    (_hDriftAI : AlgebraicIndependent k₀ (fun b : (Σ i, Marks i) × Fin 2 => drift b.1 b.2)),
    IsProper π

end

open Lean Lean.Meta Lean.Elab Lean.Elab.Command

private abbrev RawResult := Expr

private def kernelCheckRaw (e : Expr) : MetaM Unit := do
  match Lean.Kernel.check (← getEnv) (← getLCtx) e with
  | .ok _ => pure ()
  | .error ex => throwError "Actual numeric kernel precheck: {ex.toMessageData (← getOptions)}"

private partial def stripLets (t : Expr) : Expr :=
  match t.consumeMData with
  | .letE _ _ v body _ => stripLets (body.instantiate1 v)
  | e => e

private def rawAnd (t p : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  let t := stripLets t
  unless t.getAppFn.isConstOf ``And do throwError "Expected exact original physical conjunction"
  let a := t.getAppArgs
  let l := a[0]!
  let r := a[1]!
  return (l,r,mkAppN (mkConst ``And.left) #[l,r,p],mkAppN (mkConst ``And.right) #[l,r,p])

/-- Read one *actual* existential witness with exact raw constructor
    arguments; no typeclass or definitional search on its chosen value. -/
private def withActualExists (ty pf : Expr) (name : Name)
    (k : Expr → Expr → Expr → MetaM RawResult) : MetaM RawResult := do
  let t := stripLets ty
  unless t.getAppFn.isConstOf ``Exists do throwError "Expected actual witness at {name}"
  let a := t.getAppArgs
  let .lam _ dom body _ := a[1]!.consumeMData | throwError "Actual witness binder at {name}"
  let v := mkAppN (mkConst ``Classical.choose t.getAppFn.constLevels!) #[a[0]!,a[1]!,pf]
  let vp := mkAppN (mkConst ``Classical.choose_spec t.getAppFn.constLevels!) #[a[0]!,a[1]!,pf]
  withLetDecl name dom v fun x =>
    withLetDecl (Name.mkSimple ("actualTail_" ++ name.toString)) (body.instantiate1 x) vp fun h =>
      k x (body.instantiate1 x) h

private def physicalNames : Array Name :=
  #[`hProper,`hEt,`hRead,`hEtCommon,`hRegT,`hβr,`hr,`hM,`hAxes,
    `he,`hGoodD,`hδ,`hCover,`hOverlap,`hEach,`hEtBase,`hPointE,`hGood,
    `hα,`hPoint,`hOpen,`hFlat,`hGproper,`hFproper,`hGflat,`hTflat,`hrZ]

private def witnessName (n : Name) : Name :=
  match n.eraseMacroScopes with
  | `_hForeign => `hForeign
  | `_hED => `hED
  | m => m

/-- Traverse the properflat proof once, recording only the literal
    witness/field arguments of the rigid receiver schema in order. -/
private partial def selectPhysical (ty pf : Expr) (xs phys : Array Expr)
    (j nw : Nat) (k : Array Expr → Array Expr → MetaM RawResult) : MetaM RawResult := do
  match ty.consumeMData with
  | .letE n t v b nd =>
    withLetDecl n t v (fun x =>
      selectPhysical (b.instantiate1 x) pf (xs.push x) phys j nw k) (nondep := nd)
  | .forallE .. =>
    unless j == physicalNames.size && nw == 14 do
      throwError "Unexpected actual properflat packet endpoint: {j} fields/{nw} witnesses"
    withLetDecl `hAll ty pf fun x => k (xs.push x) (phys.push x)
  | t =>
    if t.getAppFn.isConstOf ``Exists then
      let a := t.getAppArgs
      let .lam n _ _ _ := a[1]!.consumeMData | throwError "Actual properflat existential binder missing"
      withActualExists t pf (witnessName n) fun x t' pf' =>
        selectPhysical t' pf' (xs ++ #[x,pf']) (phys.push x) j (nw+1) k
    else if t.getAppFn.isConstOf ``And then
      unless j < physicalNames.size do throwError "Extra unknown actual physical conjunction"
      let (l,r,hL,hR) ← rawAnd t pf
      withLetDecl physicalNames[j]! l hL fun x =>
        withLetDecl (Name.mkSimple ("actualPhysicalRest_" ++ toString j)) r hR fun next =>
          selectPhysical r next (xs ++ #[x,next]) (phys.push x) (j+1) nw k
    else throwError "Actual properflat packet not an existential/conjunction/terminal"

/-- Exact application of the rigid receiver's original raw telescope,
    with the arguments selected by the unchanged proof schema. -/
private partial def applyRigid (fn ty : Expr) (args : Array Expr)
    (j : Nat) : MetaM (Expr × Expr) := do
  if j == args.size then return (ty,mkAppN fn args)
  else match ty.consumeMData with
    | .forallE _ _ body _ =>
      applyRigid fn (body.instantiate1 args[j]!) args (j+1)
    | .letE _ _ v body _ => applyRigid fn (body.instantiate1 v) args j
    | _ => throwError "Actual rigid selected-family receiver telescope stopped at argument {j} of {args.size}"

/- Keep every original numerical field and real class, supplying the
    checked principal producer's same generic parameter at hlGeneric. -/
/-- Reconstruct the same checked B all-curve type only, without building
    a second discarded numerical proof/lambda. B's full independent
    literal already checked against B main; the final main type is never
    inspected. Supply the actual generic parameter from the chosen A. -/
private partial def finalNumericTail (ty : Expr) (tail : Array Expr)
    (hParameter : Expr) : MetaM Expr := do
  match ty.consumeMData with
  | .forallE n dom body bi =>
    if n.eraseMacroScopes == `C then
      mkForallFVars tail ty (usedLetOnly := false) (generalizeNondepLet := false)
    else if n.eraseMacroScopes == `hlGeneric then
      finalNumericTail (body.instantiate1 hParameter) tail hParameter
    else
      withLocalDecl n bi dom fun x =>
        finalNumericTail (body.instantiate1 x) (tail.push x) hParameter
  | .letE n t v body nd =>
    withLetDecl n t v (fun x =>
      finalNumericTail (body.instantiate1 x) (tail.push x) hParameter) (nondep := nd)
  | _ => throwError "Actual original marked numerical curve tail not found"

-- Read the exact same physical packet fields for every registered
-- coordinate. This theorem's inputs are the existing chosen β,r,M,
-- hAxes, hr, and hβr, not a separate marked-family assumption.
private def readbackActualArg (ctx : Array Expr) (n : Name) (dom : Expr)
    (bi : BinderInfo) : MetaM Expr := do
  let lookup (nm : Name) : MetaM Expr := do
    for x in ctx.reverse do
      if (← x.fvarId!.getDecl).userName.eraseMacroScopes == nm then
        return x
    throwError "Actual prescribed residue input missing: {nm}"
  if bi.isInstImplicit then
    synthInstance dom
  else if n.eraseMacroScopes == `R then
    inferType (← lookup `t)
  else
    lookup n.eraseMacroScopes

private partial def applyActualResidueReadback (fn ty : Expr)
    (ctx args : Array Expr) : MetaM Expr := do
  match ty.consumeMData with
  | .forallE n dom body bi =>
    if n.eraseMacroScopes == `a then
      let p ← instantiateMVars (mkAppN fn args)
      kernelCheckRaw p
      return p
    else
      let x ← readbackActualArg ctx n dom bi
      applyActualResidueReadback fn (body.instantiate1 x) ctx (args.push x)
  | .letE _ _ value body _ =>
    applyActualResidueReadback fn (body.instantiate1 value) ctx args
  | _ => throwError "Actual prescribed roster readback did not reach its all-label conclusion"

private def exactActualResidueReadback (ctx : Array Expr) : MetaM Expr := do
  let d ← getConstInfo ``BiranII.OriginalQuadraticRosterResidueDirection.actual_original_quadratic_roster_residue_direction_is_prescribed
  let fn := mkConst d.name (d.levelParams.map Level.param)
  applyActualResidueReadback fn d.type ctx #[]

private def finishActual (cart cartTy ai aiTy numeric numericTy : Expr)
    (original extras phys ctx : Array Expr) : MetaM RawResult := do
  unless extras.size == 10 && phys.size == 42 do
    throwError "Actual exact selected packet arity mismatch: extra {extras.size}; physical {phys.size}"
  -- A takes exactly k0/Field/Algebra/dir0/dir readback/drift AI.
  let aArgs := original ++ #[extras[0]!,extras[1]!,extras[2]!,extras[7]!,extras[8]!,extras[9]!] ++ phys
  let (tA,pA) ← applyRigid ai aiTy aArgs 0
  -- C takes only the original physical packet; both Cartier proofs are actual.
  let (tc,pc) ← applyRigid cart cartTy (original ++ phys) 0
  let (tV,tH,pV,pH) ← rawAnd tc pc
  withLetDecl `hV tV pV fun hV =>
    withLetDecl `hH tH pH fun hH =>
      withActualExists tA pA `l fun l tParam pParam =>
        withActualExists tParam pParam `hParameter fun hParam tRest pRest => do
          let (tRes,tAIcore,pRes,_pAIcore) ← rawAnd tRest pRest
          withLetDecl `hResidue tRes pRes fun hResidue => do
            let ctx := ctx ++ #[hV,hH,l,pParam,hParam,pRest,hResidue]
            let bArgs := original ++ #[extras[3]!,extras[4]!,extras[5]!,extras[6]!] ++ phys ++ #[hV,hH,l,hResidue]
            let (bTy,_) ← applyRigid numeric numericTy bArgs 0
            let nt ← finalNumericTail bTy #[] hParam
            -- Retain a proved equality for every prescribed coordinate from
            -- this same chosen physical packet, before any numerical weight.
            let readback ← exactActualResidueReadback ctx
            let readbackType ← inferType readback
            unless !nt.hasLooseBVars && !readback.hasMVar && !readbackType.hasMVar do
              throwError "Actual prescribed residue let not closed"
            let nt := Expr.letE `actualPrescribedResidue readbackType readback nt false
            let ty := mkApp2 (mkConst ``And) tAIcore nt
            mkForallFVars ctx ty (usedLetOnly := true) (generalizeNondepLet := false)

private partial def openNumericExtra (ty : Expr) (ctx extras : Array Expr)
    (k : Array Expr → Array Expr → MetaM RawResult) : MetaM RawResult := do
  match ty.consumeMData with
  | .forallE n dom body bi =>
    withLocalDecl n bi dom fun x => openNumericExtra (body.instantiate1 x) (ctx.push x) (extras.push x) k
  | .letE n t v body nd =>
    withLetDecl n t v (fun x =>
      openNumericExtra (body.instantiate1 x) (ctx.push x) extras k) (nondep := nd)
  | _ => k ctx extras

private partial def originalPrefix (fn ty : Expr) (args ctx : Array Expr)
    (cart cartTy ai aiTy numeric numericTy : Expr) : MetaM RawResult := do
  match ty.consumeMData with
  | .forallE n dom body bi =>
    withLocalDecl n bi dom fun x =>
      originalPrefix fn (body.instantiate1 x) (args.push x) (ctx.push x) cart cartTy ai aiTy numeric numericTy
  | .letE n t v body nd =>
    withLetDecl n t v (fun x =>
      originalPrefix fn (body.instantiate1 x) args (ctx.push x) cart cartTy ai aiTy numeric numericTy) (nondep := nd)
  | t => do
    let get (name : Name) : MetaM Expr := do
      for x in ctx.reverse do
        if (← x.fvarId!.getDecl).userName.eraseMacroScopes == name then return x
      throwError "Actual original initial argument missing: {name}"
    let extra ← mkAppM ``numericExtra #[← get `k,← get `π,← get `dir,← get `drift]
    openNumericExtra (← whnf extra) ctx #[] fun fixed extras =>
      selectPhysical t (mkAppN fn args) fixed #[] 0 0 fun all phys =>
        finishActual cart cartTy ai aiTy numeric numericTy args extras phys all

set_option maxRecDepth 4096 in
run_cmd do
  let f ← getConstInfo ``BiranII.OriginalPhysicalQuadraticSelectedFamilyProperFlatFromAffineMarks.Literal.literal_actual_original_physical_quadratic_selected_family_proper_flat_from_affine_marks
  let c ← getConstInfo ``BiranII.OriginalQuadraticFixedPhysicalCartier.Literal.literal_actual_original_quadratic_fixed_physical_cartier
  let a ← getConstInfo ``BiranII.OriginalQuadraticFixedPhysicalPrincipalAI.Literal.literal_actual_original_quadratic_fixed_physical_principal_ai
  let n ← getConstInfo ``BiranII.OriginalQuadraticFixedPhysicalFixedLNumeric.actual_original_quadratic_fixed_physical_fixed_l_numeric_with_direction
  let levels := f.levelParams
  unless c.levelParams.all levels.contains && a.levelParams.all levels.contains && n.levelParams.all levels.contains do
    throwError "Actual original rigid numeric donors have differing universe parameters"
  let fc := mkConst f.name (f.levelParams.map Level.param)
  let cc := mkConst c.name (c.levelParams.map Level.param)
  let ac := mkConst a.name (a.levelParams.map Level.param)
  let nc := mkConst n.name (n.levelParams.map Level.param)
  let ty ← liftTermElabM <| originalPrefix fc f.type #[] #[] cc c.type ac a.type nc n.type
  unless !ty.hasFVar && !ty.hasLooseBVars && !ty.hasMVar do
    throwError "Independent same-l original numeric literal not closed"
  -- Verify the unmodified independent type before aligning notation.
  liftTermElabM <| kernelCheckRaw ty
  -- The independent packet uses two private copies of the same affine
  -- base definition. Identify only these names, checking their complete
  -- types, universe parameters and bodies. No conclusion is read here.
  let fMain ← getConstInfo ``BiranII.OriginalPhysicalQuadraticSelectedFamilyProperFlatFromAffineMarks.actual_original_physical_quadratic_selected_family_proper_flat_from_affine_marks
  let cMain ← getConstInfo ``BiranII.OriginalQuadraticFixedPhysicalCartier.actual_original_quadratic_fixed_physical_cartier
  let aMain ← getConstInfo ``BiranII.OriginalQuadraticFixedPhysicalPrincipalAI.actual_original_quadratic_fixed_physical_principal_ai
  let originals := #[fMain, cMain, aMain]
  let literals := #[f, c, a]
  let mut names := #[]
  for g in originals do
    for u in g.type.getUsedConstants do
      if (privateToUserName u).toString.endsWith ".physicalSecondReesBase" then
        unless names.contains u do names := names.push u
  let mut pairs : Array (Name × Name) := #[]
  for n in ty.getUsedConstants do
    let user := (privateToUserName n).toString
    if !user.endsWith ".Literal.physicalSecondReesBase" then continue
    let some m := names.find? fun j => (privateToUserName j).toString == user.replace ".Literal." "."
      | throwError "Unmatched affine base {user}"
    let .defnInfo l ← getConstInfo n | throwError "Expected a definition"
    let .defnInfo r ← getConstInfo m | throwError "Expected a definition"
    unless l.safety == .safe && r.safety == .safe && l.levelParams == r.levelParams &&
        l.type == r.type && l.value == r.value do
      throwError "Affine bases do not have identical definitions"
    pairs := pairs.push (n, m)
  unless pairs.size == 2 do throwError "Expected precisely two pairs of affine bases"
  let aliases := pairs
  let rename (p : Array (Name × Name)) (e : Expr) := e.replace fun t => do
    let .const n ls := t | none
    let (_,m) ← p.find? fun i => i.1 == n
    some (mkConst m ls)
  for (l,r) in literals.zip originals do
    unless l.isTheorem && r.isTheorem && l.levelParams == r.levelParams &&
        rename aliases l.type == r.type do
      throwError "Different physical, Cartier or AI donor statement"
    pairs := pairs.push (l.name,r.name)
  -- Normalize the two notations and the three proofs of the now
  -- identical propositions. All data and the same selected l stay fixed.
  let independent := rename pairs ty
  let actual ← getConstInfo ``BiranII.OriginalQuadraticActualNumericFamily.actual_original_quadratic_actual_numeric_family_with_direction
  unless actual.levelParams.all levels.contains && levels.all actual.levelParams.contains do
    throwError "Independent original numeric literal universes differ"
  let proof := mkConst actual.name (actual.levelParams.map Level.param)
  liftTermElabM <| do
    kernelCheckRaw independent
    kernelCheckRaw proof
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalQuadraticActualNumericFamily.Literal.literal_actual_original_quadratic_numeric_family_with_direction
    levelParams := levels, type := independent, value := proof })

end BiranII.OriginalQuadraticActualNumericFamily.Literal
