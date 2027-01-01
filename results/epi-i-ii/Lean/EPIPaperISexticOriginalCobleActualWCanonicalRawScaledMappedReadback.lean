import EPIPaperISexticOriginalCobleActualWCanonicalRawSignedReadback
import Lean.Elab.Command

/-! Only scale the already strict original canonical native readback.
    The comparison iso is the actual raw let E, and the native M/N
    objects are read from its checked Iso type. No public canonical
    frame, raw physical chart or full original scalar join. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
open Stage11SignedNative
namespace Stage12NativeReadback

/- The genuine native scaled signed section supplies the exact same
   marked binary scope and one arbitrary actual coefficient. -/
set_option maxRecDepth 4096 in
abbrev stage12CanonicalScaledSignedGenerator
    (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K A = originalCobleGammaConormalAChart K)
    (d q : ℕ) (T : (W K).Opens) (hT' : T ≤ b K ⁻¹ᵁ V' K A)
    (c : Γ(W K,T)) : Γ(Z' K d q,T) :=
    c • signedGen K A e he d q T hT'

/-- Actual native linearity, with the comparison iso kept explicit
    so its exact original raw binder can be used in the kernel. -/
theorem stage12_native_iso_scaled_readback
    (X : Scheme.{u}) (M N : X.Modules) (E : M ≅ N) (T : X.Opens)
    (c : Γ(X,T)) (y : Γ(M,T)) (s : Γ(N,T))
    (h : E.hom.app T y = s) :
    E.hom.app T (c • y) = c • s :=
  Stage11SignedNative.native_map_scalar_value E.hom T c h

end Stage12NativeReadback
end EPIPaperISexticProj.E0AlgebraicSpecialization

open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage12NativeReadback
set_option autoImplicit false

private def stage12ScaledInstantiate (ty : Expr) (args : Array Expr) : MetaM Expr := do
  let mut out := ty
  for x in args do
    let .forallE _ _ b _ := out | throwError "wrong native scaled readback telescope"
    out := b.instantiate1 x
  pure out

private def stage12ScaledCore (scale : ConstantInfo) (us : List Level) (xs : Array Expr) :
    Nat → Expr → Expr → Expr → MetaM (Expr × Expr)
  | 0, isoType, raw, hp => do
    unless isoType.getAppFn.isConstOf ``CategoryTheory.Iso && isoType.getAppNumArgs == 4 do
      throwError "not the exact original native comparison Iso type"
    let ia := isoType.getAppArgs
    let cat := ia[0]!
    let M := ia[2]!
    let N := ia[3]!
    -- Prefer the actual raw scheme in the original Iso category if
    -- its named Scheme.Modules is preserved. Otherwise the exact
    -- already checked original W public scheme is the same source.
    let rawX :=
      match cat.getAppFn with
      | .const n _ =>
        if n.toString == "AlgebraicGeometry.Scheme.Modules" && cat.getAppNumArgs == 1
        then some cat.getAppArgs[0]! else none
      | _ => none
    let X := rawX.getD (mkAppN (mkConst ``EPIPaperISexticProj.E0AlgebraicSpecialization.Stage11SignedNative.W us) (xs.extract 0 4))
    unless raw.getAppFn.isConstOf ``Eq && raw.getAppNumArgs == 3 do
      throwError "not the exact original raw canonical Eq"
    let a := raw.getAppArgs
    unless a[1]!.getAppFn.isConstOf ``DFunLike.coe && a[1]!.getAppNumArgs == 6 do
      throwError "not actual native canonical section map application"
    let y := a[1]!.getAppArgs[5]!
    let s := a[2]!
    -- Original let E is at index 3 below E/L/hTZ/B; use it
    -- directly instead of reconstructing a public iso expression.
    let E := Expr.bvar 3
    let args := #[X,M,N,E,xs[9]!,xs[11]!,y,s,hp]
    let goal ← stage12ScaledInstantiate scale.type args
    pure (goal,mkAppN (mkConst scale.name us) args)
  | fuel+1, isoType, .letE n t v body nd, hp => do
    let (g,p) ← stage12ScaledCore scale us xs fuel
      (isoType.liftLooseBVars 0 1) body (hp.liftLooseBVars 0 1)
    pure (.letE n t v g nd, .letE n t v p false)
  | _, _, _, _ => throwError "missing actual original E/L/hTZ/B lets"

def withStage12CanonicalScaled (rawName : Name)
    (k : ConstantInfo → Expr → Expr → MetaM Unit) : MetaM Unit := do
  let schema ← getConstInfo ``stage12CanonicalScaledSignedGenerator
  let raw ← getConstInfo rawName
  let scale ← getConstInfo ``stage12_native_iso_scaled_readback
  let some body := schema.value? | throwError "missing actual scaled native generator scope"
  unless schema.levelParams == raw.levelParams && raw.levelParams == scale.levelParams do
    throwError "different original native universe"
  let us := schema.levelParams.map Level.param
  lambdaTelescope body fun xs _ => do
    unless xs.size == 12 do throwError "wrong original 11 marked inputs plus c"
    let names ← (xs.extract 4 12).mapM fun x => return (← getFVarLocalDecl x).userName.toString
    unless names == #["A","e","he","d","q","T","hT'","c"] do
      throwError "wrong original scaled native scope"
    let args := xs.extract 0 11
    let rawGoal ← stage12ScaledInstantiate raw.type args
    let .letE eName isoType _ _ _ := rawGoal | throwError "missing original E binder"
    unless eName.toString == "E" do throwError "wrong original comparison E"
    let mut cur := rawGoal
    for n in #["E","L","hTZ","B"] do
      let .letE nm _ _ b _ := cur | throwError "wrong original native canonical expression"
      unless nm.toString == n do throwError "wrong actual canonical let {nm}"
      cur := b
    let (g,p) ← stage12ScaledCore scale us xs 4 isoType rawGoal (mkAppN (mkConst raw.name us) args)
    let ty ← mkForallFVars xs g
    let proof ← mkLambdaFVars xs p
    k schema ty proof

set_option maxRecDepth 4096 in
run_cmd
  liftTermElabM do
    withStage12CanonicalScaled ``actual_stage12_canonical_raw_signed_readback fun schema ty proof => do
      Lean.addDecl (.thmDecl {
        name := `EPIPaperISexticProj.E0AlgebraicSpecialization.Stage12NativeReadback.actual_stage12_canonical_raw_scaled_mapped_readback,
        levelParams := schema.levelParams,
        type := ty,
        value := proof
      })
end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage12NativeReadback
