import EPIPaperISexticOriginalCobleActualWRawPhysicalFirstGenReadback
import EPIPaperISexticOriginalCobleActualWPhysicalAmbientSignedPublicReadback
import Lean.Elab.Command

/-! Map the exact raw physical ambient frame, before introducing any
    canonical frame. Both inputs are already strict actual native
    readbacks on the same original U₁/U₂/T tower. The scalar is exactly
    ell_d times the actual restriction of H^d. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPIPaperI.CobleSecondBlowupChart BiranII
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
open Stage11SignedNative
namespace Stage12NativeReadback

private abbrev MappedI (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev MappedOpen (A : D K) (r : actualReesIndex (MappedI K A)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K A) r).val
private abbrev MappedF := originalCobleDVRSecondGlobalWToSecond K (v K)

/- Independently typecheck the intended marked raw mapped-value
   proposition. The three underscore-prefixed inputs are real native
   proof operands used to prove it; they do not occur in its value.
   The iterated open inclusion hu₃ is discharged by the same actual
   f=i≫w comparison in the final original theorem. -/
set_option maxRecDepth 4096 in
def stage12RawMappedResultSchema
    (A : D K) (_hV : (U₀ K A).val ≤ p₀ K ⁻¹ᵁ X₀ K)
    (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K A = originalCobleGammaConormalAChart K)
    (r : actualReesIndex (MappedI K A)) (d q : ℕ)
    (T : (W K).Opens) (hT : T ≤ MappedF K ⁻¹ᵁ MappedOpen K A r)
    (_hu₃ : T ≤ w K ⁻¹ᵁ (i K ⁻¹ᵁ MappedOpen K A r))
    (_hT₀ : T ≤ g K ⁻¹ᵁ V K A) (hT' : T ≤ b K ⁻¹ᵁ V' K A) : Prop :=
    let x : Γ(S K d q,T) := ambientCompatibleFrameSection (S K d q) T
      (originalCobleActualWRawPhysicalAmbientFrame K A r d q T hT)
    let c : Γ(W K,T) := ell K d T * binaryScalar K A e he d T hT'
    (originalCobleDVRSecondWNativeAmbientSignedIso K (v K) d q).hom.app T x =
      c • signedGen K A e he d q T hT'

universe u₁ u₂
/-- Axiom-free generic native map calculation, keeping all heavy actual
    section-module arguments explicit for the kernel application. -/
theorem stage12_map_readback_then_value
    (A : Sort u₁) (B : Sort u₂) (f : A → B) (x y : A) (z : B)
    (hx : x = y) (hy : f y = z) : f x = z :=
  (congrArg f hx).trans hy

end Stage12NativeReadback
end EPIPaperISexticProj.E0AlgebraicSpecialization

open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage12NativeReadback
set_option autoImplicit false

private def stage12MappedInstantiate (ty : Expr) (args : Array Expr) : MetaM Expr := do
  let mut g := ty
  for x in args do
    let .forallE _ _ b _ := g | throwError "wrong actual mapped-value telescope"
    g := b.instantiate1 x
  pure g

private def stage12MappedRawCore (signed : ConstantInfo) (us : List Level) (xs : Array Expr) :
    Nat → Expr → Expr → MetaM (Expr × Expr)
  | 0, raw, hp => do
    let .const rawName rawLv := raw.getAppFn | throwError "not original raw Eq"
    unless rawName == ``Eq && raw.getAppNumArgs == 3 && rawLv.length == 1 do
      throwError "wrong original raw physical operands"
    let rr := raw.getAppArgs
    let fg := rr[2]!
    unless fg.getAppFn.isConstOf ``EPIPaperISexticProj.E0AlgebraicSpecialization.Stage11SignedNative.firstGen &&
        fg.getAppNumArgs == 13 do
      throwError "not the actual shared Stage11 firstGen"
    let a := fg.getAppArgs
    -- Every U₁/U₂/T and containment witness is taken from RawLeft's
    -- checked firstGen, not a separately constructed geometric choice.
    let sArgs := a.extract 0 5 ++ #[xs[5]!,xs[6]!,xs[7]!] ++
      a.extract 5 13 ++ #[xs[14]!,xs[15]!]
    let sg ← stage12MappedInstantiate signed.type sArgs
    let .const signedName signedLv := sg.getAppFn | throwError "not original signed Eq"
    unless signedName == ``Eq && sg.getAppNumArgs == 3 && signedLv.length == 1 do
      throwError "wrong actual signed-value operands"
    let ss := sg.getAppArgs
    let lhs := ss[1]!
    let aa := lhs.getAppArgs
    unless lhs.getAppFn.isConstOf ``DFunLike.coe && aa.size == 6 do
      throwError "not the actual native module hom cardinal application"
    unless aa[5]! == fg do throwError "mapped signed firstGen is not the same raw endpoint"
    let f := mkAppN lhs.getAppFn (aa.extract 0 5)
    let exactSigned := mkAppN (mkConst signed.name us) sArgs
    let result := mkAppN sg.getAppFn #[ss[0]!,mkApp f rr[1]!,ss[2]!]
    let proof := mkAppN (mkConst ``stage12_map_readback_then_value (rawLv ++ signedLv))
      #[rr[0]!,ss[0]!,f,rr[1]!,rr[2]!,ss[2]!,hp,exactSigned]
    pure (result,proof)
  | fuel+1, .letE n t v body nd, hp => do
    let (g,p) ← stage12MappedRawCore signed us xs fuel body (hp.liftLooseBVars 0 1)
    pure (.letE n t v g nd, .letE n t v p false)
  | _, _, _ => throwError "missing original raw U₁/U₂/hu₁ lets"

def withStage12MappedRaw (rawName signedName : Name)
    (k : ConstantInfo → Expr → Expr → MetaM Unit) : MetaM Unit := do
  let schema ← getConstInfo ``stage12RawMappedResultSchema
  let raw ← getConstInfo rawName
  let signed ← getConstInfo signedName
  let some val := schema.value? | throwError "missing exact marked mapped-value schema"
  unless schema.levelParams == raw.levelParams && raw.levelParams == signed.levelParams do
    throwError "different actual original universe telescope"
  let us := schema.levelParams.map Level.param
  lambdaTelescope val fun xs _ => do
    unless xs.size == 16 do throwError "not the actual 16 original inputs"
    let names ← (xs.extract 4 16).mapM fun x => return (← getFVarLocalDecl x).userName.toString
    unless names == #["A","_hV","e","he","r","d","q","T","hT","_hu₃","_hT₀","hT'"] do
      throwError "wrong original marked mapped-value scope"
    let a := xs.extract 0 5 ++ #[xs[8]!,xs[9]!,xs[10]!,xs[11]!,xs[12]!,xs[13]!]
    let rawGoal ← stage12MappedInstantiate raw.type a
    let mut cur := rawGoal
    for n in #["U₁","U₂","hu₁"] do
      let .letE nm _ _ b _ := cur | throwError "wrong exact raw frame local expression"
      unless nm.toString == n do throwError "wrong original raw frame let {nm}"
      cur := b
    let (g,p) ← stage12MappedRawCore signed us xs 3 rawGoal (mkAppN (mkConst raw.name us) a)
    let ty ← mkForallFVars xs g
    let proof ← mkLambdaFVars xs p
    k schema ty proof

set_option maxRecDepth 4096 in
run_cmd
  liftTermElabM do
    withStage12MappedRaw ``actual_stage12_raw_physical_firstGen_readback
      ``actual_stage12_signed_public_readback fun schema ty proof => do
      Lean.addDecl (.thmDecl {
        name := `EPIPaperISexticProj.E0AlgebraicSpecialization.Stage12NativeReadback.actual_stage12_raw_mapped_signed_scalar,
        levelParams := schema.levelParams,
        type := ty,
        value := proof
      })
end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage12NativeReadback
