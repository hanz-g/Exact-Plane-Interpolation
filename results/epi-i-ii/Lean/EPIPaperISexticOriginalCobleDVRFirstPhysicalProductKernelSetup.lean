import EPIPaperISexticOriginalCobleDVRFirstMarkedProductIncludedGenericXzeroSource
import EPIPaperISexticOriginalCobleOldMarkedProductIncludedGenericXzeroTarget
import Lean.Elab.Command
import Lean.Util.FindExpr

/-! The actual first X0 marked product frame maps to the same global base-field scalar as the actual positive plane-cut frame, without changing the actual included exceptional generator or the old marked product basis. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPIPaperI.CobleWholePlaneXZeroConstants
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualNativeSectionSubopenFrame
open EPI.ActualNativeRegularProductPullback EPI.ActualIdealTimesRegularFrame EPI.ActualNativePulledFrameUnit
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev Old := OriginalCobleGluedOldArm K
private abbrev j := originalCobleDVROldToFirst K v
private abbrev p := originalCobleDVRFirstProjection K v
private abbrev p₀ := originalCobleGluedOldProjection K
private abbrev J := originalCobleDVRFirstMarkedExceptionalIdeal K v
private abbrev J₀ := originalCobleOldExceptionalIdeal K
private abbrev G := originalCobleDVRPlaneGrading K
private abbrev H (i : Fin 3) := Proj.basicOpen (G K) (MvPolynomial.X i : MvPolynomial (Fin 3) (PowerSeries K))
private abbrev H₀ (i : Fin 3) := Proj.basicOpen (planeGrade K) (MvPolynomial.X i : MvPolynomial (Fin 3) K)
private abbrev V (U : (F K v).affineOpens) := originalCobleDVRSecondAffineOldOpen K v U
private abbrev ρ (U : (F K v).affineOpens) := originalCobleDVRSecondAffineReduction K v U
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- The actual old structural restriction of the one chosen scalar on the entire plane X0 chart. -/
def originalCobleActualOldXzeroFrameScalarOn (V : (Old K).Opens)
    (hV : V ≤ (p₀ K) ⁻¹ᵁ H₀ K 0) (d : ℕ) : Γ(Old K,V) :=
  (p₀ K).appLE (H₀ K 0) V hV
    (actualPlaneXZeroBaseScalar K (originalCobleActualPlaneCutXzeroScalar K d))

/-! Kernel construction of exactly the original first/old product
comparison. The original physical hA and hB telescopes are already
checked; splice their actual binders, take the real comparison iso and
included square from the strict generic theorem, and substitute the
two physical frames and the actual global plane-square proof. This
avoids elaborating a duplicate large dependent statement. -/
open Lean Lean.Meta Lean.Elab.Command
set_option maxRecDepth 4096

private partial def physicalZetaHead (e : Expr) : Expr :=
  match e with
  | .letE _ _ v b _ => physicalZetaHead (b.instantiate1 v)
  | _ => e

private def physicalInstantiateForalls (t : Expr) (xs : Array Expr) : MetaM Expr :=
  xs.foldlM (fun b x => do
    let .forallE _ _ body _ := physicalZetaHead b |
      throwError "wrong original physical comparison telescope"
    return body.instantiate1 x) t

private def physicalArgs (xs : Array Expr) (indices : Array Nat) : Array Expr :=
  indices.map (fun i => xs[i]!)

-- Original ordered 16 binders. A and B are the exact native first
-- and old inclusion theorem telescopes, not an abstract new model.
private def physicalPlan : Array (Name × Bool × Array Nat) := #[
  (`K,true,#[]),
  (`kField,true,#[0]),
  (`kCharZero,true,#[0,1]),
  (`kIsAlgClosed,true,#[0,1,2]),
  (`v,true,#[0,1,2,3]),
  (`U,true,#[0,1,2,3,4]),
  (`hi,true,#[0,1,2,3,4,5]),
  (`hU,true,#[0,1,2,3,4,5,6]),
  (`hV,false,#[0,1,2,3,4,5]),
  (`u,true,#[0,1,2,3,4,5,6,7]),
  (`hu,true,#[0,1,2,3,4,5,6,7,9]),
  (`hu₀,false,#[0,1,2,3,4,5,8,9]),
  (`hJ,true,#[0,1,2,3,4,5,6,7,9,10]),
  (`hJ₀,false,#[0,1,2,3,4,5,8,9,11]),
  (`d,true,#[0,1,2,3,4,5,6,7,9,10,12]),
  (`m,true,#[0,1,2,3,4,5,6,7,9,10,12,14])]

private partial def physicalWithBinders
    (aTy bTy : Expr) (i : Nat) (xs : Array Expr)
    (k : Array Expr → Lean.Elab.Term.TermElabM Unit) : Lean.Elab.Term.TermElabM Unit := do
  if i < physicalPlan.size then
    let (n, useA, inds) := physicalPlan[i]!
    let tail ← physicalInstantiateForalls (if useA then aTy else bTy) (physicalArgs xs inds)
    let .forallE _ dom _ bi := physicalZetaHead tail |
      throwError "missing exact original physical binder"
    withLocalDecl n bi dom fun x =>
      physicalWithBinders aTy bTy (i+1) (xs.push x) k
  else
    k xs

private def physicalFindApp (e : Expr) (nm : Name) (arity : Nat) : MetaM Expr := do
  let some a := e.find? (fun x => x.getAppFn.isConstOf nm && x.getAppNumArgs == arity)
    | throwError "missing original native physical application {nm}"
  pure a

private def physicalFindInsertion (e : Expr) : MetaM Expr := do
  let some a := e.find? (fun x =>
    (x.getAppFn.isConstOf ``EPI.ActualNativeRegularProductPullback.productι ||
      x.getAppFn.isConstOf `EPI.SchemeActualIdealTimesModule.inclusion) &&
    x.getAppNumArgs == 3) | throwError "missing actual original included ideal product"
  pure a

private partial def physicalForallCount (t : Expr) : Nat :=
  match physicalZetaHead t with
  | .forallE _ _ b _ => physicalForallCount b + 1
  | _ => 0

/-- Actual kernel data, valid under the local original 16 physical and
two included-product comparison binders. This is computational data
for separate checked premise declarations, never a new hypothesis. -/
structure ActualFirstOldPhysicalKernelData where
  xs : Array Expr
  vars : Array Expr
  levels : List Level
  levelNames : List Name
  comparisonName : Name
  comparisonType : Expr
  operands : Array Expr
  ha : Expr
  hb : Expr
  hn : Expr

/-- Exact extraction only. The continuation receives the same real
hA,hB,hN terms and actual original geometry operands used in the final
kernel comparison. No declaration or defeq is performed by extraction. -/
def withActualFirstOldPhysicalKernelData
    (k : ActualFirstOldPhysicalKernelData → Lean.Elab.Term.TermElabM Unit) :
    Lean.Elab.Term.TermElabM Unit := do
    let ai ← getConstInfo ``original_coble_actual_first_marked_product_included_generic_Xzero_source
    let bi ← getConstInfo ``original_coble_actual_old_marked_product_included_generic_Xzero_target
    let ni ← getConstInfo ``original_coble_actual_first_plane_Xzero_generic_square_value
    let gi ← getConstInfo
      ``EPI.ActualNativeRegularProductPullback.actual_native_pulled_product_same_insertion_frame_value
    let us := ai.levelParams.map Level.param
    unless bi.levelParams.length == us.length && ni.levelParams.length == us.length &&
        gi.levelParams.length == us.length do
      throwError "wrong actual geometry universes"
    let aTy := ai.type.instantiateLevelParams ai.levelParams us
    let bTy := bi.type.instantiateLevelParams bi.levelParams us
    let nTy := ni.type.instantiateLevelParams ni.levelParams us
    let gTy := gi.type.instantiateLevelParams gi.levelParams us
    unless physicalForallCount aTy == 13 && physicalForallCount bTy == 12 &&
        physicalForallCount nTy == 9 && physicalForallCount gTy == 20 do
      throwError "wrong strict first/old/square/same-insertion signatures"
    physicalWithBinders aTy bTy 0 #[] fun xs => do
      unless xs.size == 16 do throwError "wrong original physical argument order"
      let aa := physicalArgs xs #[0,1,2,3,4,5,6,7,9,10,12,14,15]
      let ba := physicalArgs xs #[0,1,2,3,4,5,8,9,11,13,14,15]
      let na := physicalArgs xs #[0,1,2,3,4,5,7,8,14]
      let ha := mkAppN (mkConst ai.name us) aa
      let hb := mkAppN (mkConst bi.name us) ba
      let hn := mkAppN (mkConst ni.name us) na
      let aResult ← physicalInstantiateForalls aTy aa
      let bt ← physicalInstantiateForalls bTy ba
      let nt ← physicalInstantiateForalls nTy na
      let some (_,al,ar) := (physicalZetaHead aResult).eq? |
        throwError "wrong actual first insertion equality"
      let some (_,bl,br) := (physicalZetaHead bt).eq? |
        throwError "wrong actual old insertion equality"
      let some (_,nl,nr) := (physicalZetaHead nt).eq? |
        throwError "wrong actual first plane square equality"
      let ap ← physicalFindInsertion al
      let bp ← physicalFindInsertion bl
      let i := ap.getAppArgs[1]!
      let d0 := bp.getAppArgs[1]!
      let M0 := ap.getAppArgs[2]!
      let N0 := bp.getAppArgs[2]!
      let A := al.getAppArgs.back!
      let B := bl.getAppArgs.back!
      unless A.getAppFn.isConstOf ``ambientCompatibleFrameSection &&
          B.getAppFn.isConstOf ``ambientCompatibleFrameSection &&
          ar.getAppFn.isConstOf ``HSMul.hSMul &&
          br.getAppFn.isConstOf ``HSMul.hSMul &&
          nr.getAppFn.isConstOf ``HSMul.hSMul do
        throwError "wrong actual physical frame or weighted coefficient"
      let af := A.getAppArgs.back!
      let bf := B.getAppArgs.back!
      let ac := ar.getAppArgs.back!
      let bc := br.getAppArgs.back!
      unless af.getAppFn.isConstOf ``original_Coble_DVR_first_physical_ambient_frame &&
          bf.getAppFn.isConstOf ``originalCobleActualOldPhysicalMarkedProductFrame &&
          ac.getAppFn.isConstOf ``ambientCompatibleFrameSection &&
          bc.getAppFn.isConstOf ``ambientCompatibleFrameSection do
        throwError "wrong literal first/old physical frames"
      let U0 := A.getAppArgs[A.getAppNumArgs-2]!
      let cf := ac.getAppArgs.back!
      let kf := bc.getAppArgs.back!
      let ra := ar.getAppArgs
      let r0 := ra[ra.size-2]!
      -- The outer section is the last argument to E.hom.app, and
      -- its last argument is the actual compared pullback frame.
      -- Do not select an unrelated occurrence in its dependent types.
      let sq := nl.getAppArgs.back!
      unless sq.getAppFn.isConstOf ``ambientCompatibleFrameSection do
        throwError "wrong literal outer square section head {sq.getAppFn}"
      let pf := sq.getAppArgs.back!
      unless pf.getAppFn.isConstOf ``pullbackOpenFrame && pf.getAppNumArgs == 6 do
        throwError "wrong literal outer square pullback frame head/arity {pf.getAppFn} / {pf.getAppNumArgs}"
      let pfArgs := pf.getAppArgs
      let X0 := pfArgs[0]!
      let Y0 := pfArgs[1]!
      -- Use the exact original g-map in the outer frame of the
      -- already checked actual square. No separate eager conversion
      -- of its private reducible abbreviation. The independent literal
      -- audit checks the actual named old inclusion and entire output.
      let f0 := pfArgs[2]!
      let di ← getConstInfo ``originalCobleDVRFirstPulledPlaneTwist_old_actual_iso
      let dIso ← physicalFindApp nl di.name (physicalForallCount di.type)
      -- Exact scalar operand from this same strict actual hN equation.
      -- Its definitionally equal named original scalar is checked in
      -- the independent full original signature; avoid introducing
      -- an extra dependent conversion inside the kernel application.
      let nrArgs := nr.getAppArgs
      let s0 := nrArgs[nrArgs.size-2]!
      unless (s0.find? (fun x => x.getAppFn.isConstOf
          ``originalCobleActualPlaneCutXzeroScalar)).isSome do
        throwError "missing the exact original whole-plane scalar"
      let fixed := #[X0,Y0,f0,i,d0,M0,N0]
      let et ← physicalInstantiateForalls gTy fixed
      let .forallE _ eDom eBody eBi := physicalZetaHead et |
        throwError "missing actual product comparison iso type"
      withLocalDecl `e eBi eDom fun ev => do
        let dTail := eBody.instantiate1 ev
        let .forallE _ _ dBody _ := physicalZetaHead dTail |
          throwError "missing actual ambient comparison iso type"
        let eTail := dBody.instantiate1 dIso
        let .forallE _ heDom _ heBi := physicalZetaHead eTail |
          throwError "missing actual included-product square"
        withLocalDecl `he heBi heDom fun hv => do

          let operands := fixed ++ #[ev,dIso,hv,U0,af,cf,bf,kf,r0,s0]
          unless operands.size == 17 do throwError "wrong actual generic comparison operand operands"
          k { xs := xs, vars := xs ++ #[ev,hv], levels := us,
              levelNames := ai.levelParams, comparisonName := gi.name,
              comparisonType := gTy, operands := operands, ha := ha, hb := hb, hn := hn }

/-- Exactly the next premise domain of the already checked generic
same-insertion theorem instantiated with the true physical operands. -/
def actualFirstOldPhysicalPremiseType (D : ActualFirstOldPhysicalKernelData)
    (n : Nat) : MetaM Expr := do
  let more := if n == 0 then #[] else if n == 1 then #[D.ha] else #[D.ha,D.hb]
  unless n < 3 do throwError "wrong actual physical premise index"
  let tail ← physicalInstantiateForalls D.comparisonType (D.operands ++ more)
  let .forallE _ dom _ _ := physicalZetaHead tail |
    throwError "missing exact instantiated physical premise"
  pure dom

def actualFirstOldPhysicalPremiseProof (D : ActualFirstOldPhysicalKernelData)
    (n : Nat) : Expr :=
  if n == 0 then D.ha else if n == 1 then D.hb else D.hn

/-- Close a type or value directly over the indicated actual free
variables. Each dependent binder domain is abstracted over exactly the
earlier original variables; there is no inferType or Meta defeq. -/
def actualFirstOldPhysicalClose (isLambda : Bool) (vars : Array Expr)
    (body : Expr) : MetaM Expr := do
  let mut out := body.abstract vars
  for j in [:vars.size] do
    let i := vars.size-1-j
    let l ← vars[i]!.fvarId!.getDecl
    let dom := l.type.abstract (vars.extract 0 i)
    out := if isLambda then .lam l.userName dom out l.binderInfo
      else .forallE l.userName dom out l.binderInfo
  unless !out.hasFVar && !out.hasMVar && !out.hasLooseBVars do
    throwError "actual physical telescope abstraction is not closed"
  pure out

def actualFirstOldPhysicalFinalType (D : ActualFirstOldPhysicalKernelData)
    (proofs : Array Expr) : MetaM Expr := do
  unless proofs.size == 3 do throwError "missing exact checked physical premises"
  physicalInstantiateForalls D.comparisonType (D.operands ++ proofs)

def actualFirstOldPhysicalFinalProof (D : ActualFirstOldPhysicalKernelData)
    (proofs : Array Expr) : Expr :=
  mkAppN (mkConst D.comparisonName D.levels) (D.operands ++ proofs)

end EPIPaperISexticProj.E0AlgebraicSpecialization
