import EPIPaperISexticOriginalCobleActualWMappedPhysicalAmbientValuesEqual
import EPIPaperISexticOriginalCobleActualWPhysicalAmbientCanonicalScalarCombinedData
import Lean.Elab.Command

/-! Complete the exact original physical ambient scalar theorem.
    Its two native mapped values are now already equal, on the
    original 15-input scope. The native comparison iso alone is
    injective. Extract the very first map iso from the checked
    equality, and the original raw E and native M/N from the
    canonical E let. Check only their actual iso identity, not a
    whole-frame or two-readbacks conversion. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage12NativeReadback
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem stage12_native_iso_reflexive
    (X : Scheme.{u}) (M N : X.Modules) (E : M ≅ N) :
    E = E := rfl

/-- Only native injectivity, after equality of the actual two iso
    objects and the already checked actual mapped value equality. -/
theorem stage12_native_identical_iso_apps_injective
    (X : Scheme.{u}) (M N : X.Modules) (E₁ E₂ : M ≅ N) (T : X.Opens)
    (x y : Γ(M,T)) (hE : E₁ = E₂)
    (h : E₁.hom.app T x = E₂.hom.app T y) :
    x = y := by
  cases hE
  exact (ConcreteCategory.bijective_of_isIso (E₁.hom.app T)).injective h

end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage12NativeReadback

open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage12NativeReadback
set_option autoImplicit false

private def stage12InjectInstantiate (ty : Expr) (args : Array Expr) : MetaM Expr := do
  let mut out := ty
  for x in args do
    let .forallE _ _ b _ := out | throwError "wrong native injectivity telescope"
    out := b.instantiate1 x
  pure out

private def stage12InjectEqArgs (e : Expr) : MetaM (Array Expr) := do
  unless e.getAppFn.isConstOf ``Eq && e.getAppNumArgs == 3 do
    throwError "not an exact actual Eq"
  pure e.getAppArgs

private def stage12InjectMapArgs (e : Expr) : MetaM (Array Expr) := do
  unless e.getAppFn.isConstOf ``DFunLike.coe && e.getAppNumArgs == 6 do
    throwError "not an exact original native map application"
  pure e.getAppArgs

private def stage12InjectSmulArgs (e : Expr) : MetaM (Array Expr) := do
  unless e.getAppFn.isConstOf ``HSMul.hSMul && e.getAppNumArgs == 6 do
    throwError "not the exact actual coefficient times canonical section"
  pure e.getAppArgs

/-- Search only raw checked application/projection syntax of the
    first native map, without reduction, inference or rewriting of
    a chart or sheaf. Match the full original comparison Iso. -/
private partial def stage12FindExactNativeIso (e : Expr) : Option Expr :=
  if e.getAppFn.isConstOf ``EPIPaperISexticProj.E0AlgebraicSpecialization.originalCobleDVRSecondWNativeAmbientSignedIso &&
      e.getAppNumArgs == 7 then some e
  else
    match e with
    | .app f a =>
      match stage12FindExactNativeIso a with
      | some z => some z
      | none => stage12FindExactNativeIso f
    | .proj _ _ a => stage12FindExactNativeIso a
    | .mdata _ a => stage12FindExactNativeIso a
    | _ => none

private def stage12InjectCanonCore (inj refl : ConstantInfo) (us : List Level) (xs : Array Expr) :
    Nat → Expr → Expr → Expr → MetaM (Expr × Expr)
  | 0, isoType, mapped, hp => do
    unless isoType.getAppFn.isConstOf ``CategoryTheory.Iso && isoType.getAppNumArgs == 4 do
      throwError "not the checked raw canonical comparison Iso type"
    let ia := isoType.getAppArgs
    let cat := ia[0]!
    let M := ia[2]!
    let N := ia[3]!
    let rawX :=
      match cat.getAppFn with
      | .const n _ =>
        if n.toString == "AlgebraicGeometry.Scheme.Modules" && cat.getAppNumArgs == 1
        then some cat.getAppArgs[0]! else none
      | _ => none
    let X := rawX.getD (mkAppN (mkConst ``EPIPaperISexticProj.E0AlgebraicSpecialization.Stage11SignedNative.W us) (xs.extract 0 4))
    let a ← stage12InjectEqArgs mapped
    let left ← stage12InjectMapArgs a[1]!
    let right ← stage12InjectMapArgs a[2]!
    let x := left[5]!
    let y := right[5]!
    let _ ← stage12InjectSmulArgs y
    let some E₁ := stage12FindExactNativeIso left[4]!
      | throwError "no exact original signed comparison iso in actual mapped-left hom"
    let ea := E₁.getAppArgs
    unless ea.extract 0 4 == xs.extract 0 4 && ea[5]! == xs[9]! && ea[6]! == xs[10]! do
      throwError "actual mapped-left iso has different original K/d/q"
    -- Original canonical E remains the fourth binder below
    -- E/L/hTZ/B. The checked raw type gives its actual M/N.
    let E₂ := Expr.bvar 3
    let hE := mkAppN (mkConst refl.name us) #[X,M,N,E₁]
    let args := #[X,M,N,E₁,E₂,xs[11]!,x,y,hE,hp]
    let goal ← stage12InjectInstantiate inj.type args
    pure (goal,mkAppN (mkConst inj.name us) args)
  | fuel+1, isoType, .letE n t v body nd, hp => do
    let (g,p) ← stage12InjectCanonCore inj refl us xs fuel
      (isoType.liftLooseBVars 0 1) body (hp.liftLooseBVars 0 1)
    pure (.letE n t v g nd, .letE n t v p false)
  | _, _, _, _ => throwError "missing original E/L/hTZ/B native lets"

private def stage12InjectRawCore (inj refl : ConstantInfo) (us : List Level) (xs : Array Expr) :
    Nat → Expr → Expr → MetaM (Expr × Expr)
  | 0, mapped, hp => do
    let .letE nm isoType _ _ _ := mapped | throwError "missing exact original raw canonical E binder"
    unless nm.toString == "E" do throwError "wrong actual raw canonical E"
    stage12InjectCanonCore inj refl us xs 4 isoType mapped hp
  | fuel+1, .letE n t v body nd, hp => do
    let (g,p) ← stage12InjectRawCore inj refl us xs fuel body (hp.liftLooseBVars 0 1)
    pure (.letE n t v g nd, .letE n t v p false)
  | _, _, _ => throwError "missing original raw U₁/U₂/hu₁ native lets"

def withStage12FinalMappedInjectivity (mappedName : Name)
    (k : ConstantInfo → Expr → Expr → MetaM Unit) : MetaM Unit := do
  let mapped ← getConstInfo mappedName
  let inj ← getConstInfo ``stage12_native_identical_iso_apps_injective
  let refl ← getConstInfo ``stage12_native_iso_reflexive
  unless mapped.levelParams == inj.levelParams && inj.levelParams == refl.levelParams do
    throwError "different actual original universe"
  let us := mapped.levelParams.map Level.param
  forallTelescope mapped.type fun xs goal => do
    unless xs.size == 15 do throwError "wrong original physical ambient input count"
    let names ← (xs.extract 4 15).mapM fun x => return (← getFVarLocalDecl x).userName.toString
    unless names == #["A","_hV","e","he","r","d","q","T","hT","_hT₀","hT'"] do
      throwError "wrong original native mapped-value scope"
    let mut cur := goal
    for nm in #["U₁","U₂","hu₁","E","L","hTZ","B"] do
      let .letE n _ _ body _ := cur | throwError "wrong actual original mapped lets"
      unless n.toString == nm do throwError "wrong original native mapped let {n}"
      cur := body
    let (g,p) ← stage12InjectRawCore inj refl us xs 3 goal (mkAppN (mkConst mapped.name us) xs)
    let ty ← mkForallFVars xs g
    let proof ← mkLambdaFVars xs p
    k mapped ty proof

/-! Audit exact original operands against the already native-checked
    Combined type. Compare original binder domains, original raw and
    canonical lets, exact x, c, y; do not require a whole public
    scalar typeclass alias unification. The native proof separately
    checks the actual native section type. -/
def auditStage12OriginalCombinedOperands (combinedName : Name) (ty : Expr) : MetaM Unit := do
  let combined ← getConstInfo combinedName
  let some expected := combined.value? | throwError "missing separately checked Combined Prop value"
  let mut a := ty
  let mut b := expected
  for j in List.range 15 do
    let .forallE _ da ba _ := a | throwError "missing final original native binder"
    let .forallE _ db bb _ := b | throwError "missing combined original native binder"
    unless da == db do throwError "original binder domain mismatch at {j}"
    a := ba
    b := bb
  for n in #["U₁","U₂","hu₁","E","L","hTZ","B"] do
    let .letE na ta va ba _ := a | throwError "missing original final let"
    let .letE nb tb vb bb _ := b | throwError "missing original combined let"
    unless na.toString == n && nb.toString == n && ta == tb && va == vb do
      throwError "original native let/type/value mismatch at {n}"
    a := ba
    b := bb
  let aa ← stage12InjectEqArgs a
  let bb ← stage12InjectEqArgs b
  let smA ← stage12InjectSmulArgs aa[2]!
  let smB ← stage12InjectSmulArgs bb[2]!
  unless aa[1]! == bb[1]! && smA[4]! == smB[4]! && smA[5]! == smB[5]! do
    throwError "actual raw frame, exact scalar, or original canonical frame differs from Combined"

set_option maxRecDepth 4096 in
run_cmd
  liftTermElabM do
    withStage12FinalMappedInjectivity ``actual_stage12_mapped_physical_ambient_values_equal fun _ ty _ =>
      auditStage12OriginalCombinedOperands ``stage12OriginalNativeCombinedType ty

set_option maxRecDepth 4096 in
run_cmd
  liftTermElabM do
    withStage12FinalMappedInjectivity ``actual_stage12_mapped_physical_ambient_values_equal fun d ty proof => do
      Lean.addDecl (.thmDecl {
        name := `EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_actual_W_raw_physical_ambient_frame_scalar_coefficient,
        levelParams := d.levelParams,
        type := ty,
        value := proof
      })
end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage12NativeReadback
