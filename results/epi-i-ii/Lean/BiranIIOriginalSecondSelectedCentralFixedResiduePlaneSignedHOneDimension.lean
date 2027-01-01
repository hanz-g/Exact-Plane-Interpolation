import BiranIIOriginalSecondSelectedCentralFixedResidueHOneDimension
import EPISharedNativeOriginalSignedPlaneHOneZero
import EPIPaperICriticalOriginalProjectivePlaneProper
import Lean.Elab.Command
import Lean.Meta.AppBuilder

/-! Signed original coordinate plane specialization of the full same-alpha
selected central H¹ dimension theorem. The original family, affine charts,
all labelled marking and graph data, and the selected residue stay fixed.
Only the actual base and its signed twisting line are specialized; their
native separatedness/integrality/frames and H¹ finiteness are proved. -/
namespace BiranII.OriginalSecondSelectedCentralFixedResiduePlaneSignedHOneDimension
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIPaperI.CriticalOriginalProjectivePlaneProper
open BiranII.NativeStandardProjectivePlaneIntegral
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open EPIShared.NativeOriginalSignedPlaneHOneZero
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

def signedPlaneScheme (k : Type u) [Field k] : Scheme.{u} := Proj (planeGrading k)

def signedPlaneProjection (k : Type u) [Field k] :
    signedPlaneScheme k ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecCoeff (R := k) (planeGrading k)

def signedPlaneLine (k : Type u) [Field k] (D : ℤ) :
    (signedPlaneScheme k).Modules :=
  Proj.twistingSheaf (planeGrading k) D

theorem signedPlaneSeparated (k : Type u) [Field k] :
    IsSeparated (signedPlaneProjection k) := by
  let _ : IsProper (signedPlaneProjection k) := original_projective_plane_to_coefficient_isProper k
  infer_instance

theorem signedPlaneIntegral (k : Type u) [Field k] :
    AlgebraicGeometry.IsIntegral (signedPlaneScheme k) :=
  actual_native_coordinate_projective_space_integral (k := k) (0 : Fin 3)

theorem signedPlaneLineFrames (k : Type u) [Field k] (D : ℤ) :
    HasNativeCofinalFrames (signedPlaneLine k D) := by
  have hCov : (⨆ i : Fin 3, Proj.basicOpen (planeGrading k) (MvPolynomial.X i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (planeGrading k) MvPolynomial.X
      (MvPolynomial.irrelevant_eq_span_X (Fin 3) k).le
  exact proj_hasNativeCofinalFrames (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) k)
      (fun i => MvPolynomial.X_mem_homogeneousSubmodule i) hCov D

theorem signedPlaneBaseHOneFinite (k : Type u) [Field k] (D : ℤ) :
    let _ : (signedPlaneScheme k).Over (Spec (CommRingCat.of k)) := ⟨signedPlaneProjection k⟩
    Module.Finite k (Cohomology (signedPlaneLine k D) 1) := by
  let _ : (signedPlaneScheme k).Over (Spec (CommRingCat.of k)) := ⟨signedPlaneProjection k⟩
  let _ : Subsingleton (Cohomology (signedPlaneLine k D) 1) := actual_original_signed_plane_HOne_zero k D
  exact Module.Finite.of_finite

end
end BiranII.OriginalSecondSelectedCentralFixedResiduePlaneSignedHOneDimension

namespace BiranII.OriginalSecondSelectedCentralFixedResiduePlaneSignedHOneDimension
open Lean Lean.Meta Lean.Elab Command
set_option autoImplicit false

/-- Small exact native coordinate plane operands. Expand the three definitions
    before insertion, so the specialized target literally has the original
    polynomial Proj, coefficient morphism and signed twisting sheaf. -/
def originalPlaneOperandDefs : CoreM (Array Expr) := do
  let .defnInfo y ← getConstInfo ``signedPlaneScheme | throwError "Expected actual coordinate plane definition"
  let .defnInfo π ← getConstInfo ``signedPlaneProjection | throwError "Expected actual plane projection definition"
  let .defnInfo l ← getConstInfo ``signedPlaneLine | throwError "Expected actual signed plane twist definition"
  unless y.levelParams == [`u] && π.levelParams == [`u] && l.levelParams == [`u] do
    throwError "Actual small plane operand universes differ"
  return #[y.value,π.value,l.value]

private def atPlaneIndex (ops : Array Expr) (n : Nat) : Option Expr :=
  match n with
  | 4 => some ops[0]!
  | 5 => some ops[1]!
  | 23 => some ops[2]!
  | 24 => some ops[3]!
  | 43 => some ops[4]!
  | 44 => some ops[5]!
  | 45 => some ops[6]!
  | _ => none

/-- Specialize exactly seven original forall binders. Insert one signed D
    parameter after k,R,Field,CommRing. Preserve all other original forall
    and let binders and their dependencies. Can be applied independently
    to the actual raw F1 literal telescope for the literal audit. -/
partial def specializeOriginalPlane
    (defs : Array Expr) (ty proof : Expr) (n nl : Nat) (ops : Array Expr) :
    Option (Expr × Expr) := do
  if n == 4 && ops.isEmpty then
    unless defs.size == 3 do none
    let k := mkBVar 4
    let f := mkBVar 2
    let D := mkBVar 0
    let lv := [Level.param `u]
    let actualOps := #[
      defs[0]!.beta #[k,f], defs[1]!.beta #[k,f],
      mkApp2 (Lean.mkConst ``signedPlaneSeparated lv) k f,
      mkApp2 (Lean.mkConst ``signedPlaneIntegral lv) k f,
      defs[2]!.beta #[k,f,D],
      mkApp3 (Lean.mkConst ``signedPlaneLineFrames lv) k f D,
      mkApp3 (Lean.mkConst ``signedPlaneBaseHOneFinite lv) k f D]
    let (t,p) ← specializeOriginalPlane defs (ty.liftLooseBVars 0 1) (proof.liftLooseBVars 0 1) n nl actualOps
    return (.forallE `D (Lean.mkConst ``Int) t .default, .lam `D (Lean.mkConst ``Int) p .default)
  match ty with
  | .forallE m dom b bi =>
      if !ops.isEmpty then
        if let some a := atPlaneIndex ops n then
          return ← specializeOriginalPlane defs (b.instantiate1 a) (mkApp proof a) (n+1) nl ops
      let (t,p) ← specializeOriginalPlane defs b (.app (proof.liftLooseBVars 0 1) (.bvar 0))
        (n+1) nl (ops.map fun e => e.liftLooseBVars 0 1)
      return (.forallE m dom t bi, .lam m dom p bi)
  | .letE m dom val b nd =>
      let (t,p) ← specializeOriginalPlane defs b (proof.liftLooseBVars 0 1)
        n (nl+1) (ops.map fun e => e.liftLooseBVars 0 1)
      return (.letE m dom val t nd, .letE m dom val p false)
  | .mdata _ b => specializeOriginalPlane defs b proof n nl ops
  | _ =>
      unless n == 55 && nl >= 46 && ops.size == 7 do none
      return (ty,proof)

set_option maxRecDepth 4096 in
run_cmd do
  let held := ``BiranII.OriginalSecondSelectedCentralFixedResidueHOneDimension.actual_original_second_selected_central_HOne_dimension_on_residue
  let c ← getConstInfo held
  unless c.levelParams == [`u,`w,`w'] do throwError "Original F1 native universes differ"
  let defs ← liftCoreM originalPlaneOperandDefs
  let some (t,p) := specializeOriginalPlane defs c.type
      (Lean.mkConst held (c.levelParams.map Level.param)) 0 0 #[]
    | throwError "Original actual F1 native 55-forall specialization spine differs"
  unless !t.hasLooseBVars && !p.hasLooseBVars && !t.hasFVar && !p.hasFVar && !t.hasMVar && !p.hasMVar do
    throwError "Original signed plane specialized native proposition/application not closed"
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalSecondSelectedCentralFixedResiduePlaneSignedHOneDimension.actual_original_second_selected_central_plane_signed_HOne_dimension_on_residue
    levelParams := c.levelParams, type := t, value := p })

end BiranII.OriginalSecondSelectedCentralFixedResiduePlaneSignedHOneDimension
