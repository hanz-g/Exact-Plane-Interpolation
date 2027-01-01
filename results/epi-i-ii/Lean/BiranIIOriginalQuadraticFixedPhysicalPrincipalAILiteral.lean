import BiranIIOriginalQuadraticFixedPhysicalPrincipalAI
import AuditBiranIIOriginalPhysicalQuadraticSelectedFamilyProperFlatFromAffineMarksLiteral
import BiranIIOriginalQuadraticChosenPrincipalNumericAILiteral
import BiranIIOriginalQuadraticSelectedParameterReadbackLiteral
import Lean.Elab.Command

/-! The fixed physical packet receiver opens the exact checked quadratic
proper-flat native witness schema as rigid variables,
then produces the actual existential principal formal lift at the actual
alpha residue with its full canonical generic-mark AI readback. The chosen
branch is used later unchanged by the numerical receiver. No H0 or fake axes. -/
namespace BiranII.OriginalQuadraticFixedPhysicalPrincipalAI.Literal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w w'

/-- Only a typed extra-input telescope for the raw actual theorem
assembler. Its terminal proposition is never used as a proof. -/
private def numericExtra (k : Type u) [Field k] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (CommRingCat.of k)) {ι : Type w} {Marks : ι → Type w'}
    (dir drift : (Σ i, Marks i) → Fin 2 → k) : Prop :=
  ∀ (k₀ : Type u) [Field k₀] [Algebra k₀ k]
    (dir₀ : (Σ i, Marks i) × Fin 2 → k₀)
    (_hDirRead : ∀ (a : Σ i, Marks i) (j : Fin 2),
      dir a j = algebraMap k₀ k (dir₀ (a,j)))
    (_hDriftAI : AlgebraicIndependent k₀ (fun b : (Σ i, Marks i) × Fin 2 => drift b.1 b.2)),
    IsProper π

private def flattenDrift {k : Type u} {ι : Type w} {Marks : ι → Type w'}
    (d : (Σ i, Marks i) → Fin 2 → k) : (Σ i, Marks i) × Fin 2 → k :=
  fun b => d b.1 b.2

private theorem axisSubstitute {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {d d' b : k} {x y t : R} (hd : d = d')
    (h : x = y * (algebraMap k R d + t * algebraMap k R b)) :
    x = y * (algebraMap k R d' + t * algebraMap k R b) := by
  simpa only [← hd] using h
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

private def actualBetaReadback (ctx : Array Expr) (n : Name) (ty : Expr) : MetaM Expr := do
  let pf ← mkAppM ``BiranII.OriginalQuadraticSelectedParameterReadback.Literal.literal_actual_original_quadratic_selected_parameter_readback #[← getRaw ctx `t, ← getRaw ctx `β, ← getRaw ctx `hRead]
  let hp ← if n == `hβ then rawLeft pf else rawRight pf
  unless ← withTransparency .all (isDefEq (← inferType hp) ty) do
    throwError "Original canonical {n} readback does not match exact chosen parameter: {← inferType hp}; expected {ty}"
  return hp

private def actualAxisRaw (ctx : Array Expr) (ty : Expr) : MetaM Expr := do
  forallTelescopeReducing ty fun as _ => do
    unless as.size == 2 do throwError "Expected original actual graph axes per mark and coordinate"
    let hf ← getRaw ctx `hDirRead
    let ha ← getRaw ctx `hAxes
    let pf ← mkAppM ``axisSubstitute #[mkAppN hf as,mkAppN ha as]
    mkLambdaFVars as pf

private def remapArg (ctx : Array Expr) (n : Name) (ty : Expr) (bi : BinderInfo) : MetaM Expr := do
  let n := witnessName n
  if bi.isInstImplicit then synthInstance ty
  else match n with
    | `R => inferType (← getRaw ctx `t)
    | `r => mkAppM ``CommRingCat.Hom.hom #[← getRaw ctx `r]
    | `hβ | `hβc => actualBetaReadback ctx n ty
    | `hβMap => getRaw ctx `hRead
    | `hAxesRaw => actualAxisRaw ctx ty
    | `K₀ => getRaw ctx `K
    | `_hPoint => getRaw ctx `hPoint
    | `dir => getRaw ctx `dir₀
    | `drift => mkAppM ``flattenDrift #[← getRaw ctx `drift]
    | `hb => getRaw ctx `hDriftAI
    | _ => getRaw ctx n

/-- Instantiate a strictly checked local witness donor's actual prefix. Only its existing
arguments are supplied. Dependent let definitions are substituted, derived from the given data. -/
private partial def applyWitnessDonor (fn ty : Expr) (args ctx : Array Expr) : MetaM RawResult := do
  match ty.consumeMData with
  | .forallE n dom b bi =>
    let x ← remapArg ctx n.eraseMacroScopes dom bi
    applyWitnessDonor fn (b.instantiate1 x) (args.push x) ctx
  | .letE _ _ v b _ =>
    applyWitnessDonor fn (b.instantiate1 v) args ctx
  | t => return (t,mkAppN fn args)

private partial def openNumericExtra (ty : Expr) (ctx : Array Expr)
    (k : Array Expr → MetaM RawResult) : MetaM RawResult := do
  match ty.consumeMData with
  | .forallE n dom b bi =>
    withLocalDecl n bi dom fun x => openNumericExtra (b.instantiate1 x) (ctx.push x) k
  | .letE n t v b nd =>
    withLetDecl n t v (fun x => openNumericExtra (b.instantiate1 x) (ctx.push x) k) (nondep := nd)
  | _ => k ctx

private partial def actualFixedPacketPrefix (ty : Expr) (ctx : Array Expr)
    (ai aiTy : Expr) : MetaM RawResult := do
  match ty.consumeMData with
  | .forallE n dom b bi =>
    withLocalDecl n bi dom fun x =>
      actualFixedPacketPrefix (b.instantiate1 x) (ctx.push x) ai aiTy
  | .letE n t v b nd =>
    withLetDecl n t v (fun x =>
      actualFixedPacketPrefix (b.instantiate1 x) (ctx.push x) ai aiTy) (nondep := nd)
  | t => do
    let extra ← mkAppM ``numericExtra #[← getRaw ctx `k,← getRaw ctx `π,
      ← getRaw ctx `dir,← getRaw ctx `drift]
    openNumericExtra (← whnf extra) ctx fun all =>
      openSelectedPhysical t all 0 0 fun fixed => do
        let (aiResult,aiProof) ← applyWitnessDonor ai aiTy #[] fixed
        return (← mkForallFVars fixed aiResult (usedLetOnly := true) (generalizeNondepLet := false),
          ← mkLambdaFVars fixed aiProof (usedLetOnly := true) (generalizeNondepLet := false))

set_option maxRecDepth 4096 in
run_cmd do
  let f ← getConstInfo ``BiranII.OriginalPhysicalQuadraticSelectedFamilyProperFlatFromAffineMarks.Literal.literal_actual_original_physical_quadratic_selected_family_proper_flat_from_affine_marks
  let a ← getConstInfo ``BiranII.OriginalQuadraticChosenPrincipalNumericAI.Literal.literal_actual_original_quadratic_chosen_principal_numeric_ai
  let levels := f.levelParams
  unless a.levelParams.all levels.contains do
    throwError "Actual original numeric donors have differing universe parameters"
  let ac := mkConst a.name (a.levelParams.map Level.param)
  let (ty,_independentProof) ← liftTermElabM <| actualFixedPacketPrefix f.type #[] ac a.type
  unless !ty.hasFVar && !ty.hasLooseBVars && !ty.hasMVar do
    throwError "Actual numeric genuine chosen family not closed"
  let actual ← getConstInfo ``BiranII.OriginalQuadraticFixedPhysicalPrincipalAI.actual_original_quadratic_fixed_physical_principal_ai
  unless actual.levelParams.all levels.contains && levels.all actual.levelParams.contains do
    throwError "Independent original numeric literal universes differ"
  let proof := mkConst actual.name (actual.levelParams.map Level.param)
  liftTermElabM <| do
    kernelCheckRaw ty
    kernelCheckRaw proof
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalQuadraticFixedPhysicalPrincipalAI.Literal.literal_actual_original_quadratic_fixed_physical_principal_ai
    levelParams := levels, type := ty, value := proof })

end BiranII.OriginalQuadraticFixedPhysicalPrincipalAI.Literal
