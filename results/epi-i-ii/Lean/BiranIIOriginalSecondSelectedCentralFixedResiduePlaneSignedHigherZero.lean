import BiranIIOriginalSecondSelectedCentralFixedResidueHigherZeroIff
import BiranIIOriginalSecondSelectedCentralFixedResiduePlaneSignedHOneDimension
import EPISharedNativeOriginalSignedPlaneHigherZero
import Lean.Elab.Command
import Lean.Meta.AppBuilder

/-! The same actual original central fiber for signed Fin3 twisting line, D ≥ -2. No H² premise is supplied; use the checked actual plane higher vanishing and the original same-alpha central higher iff. -/
namespace BiranII.OriginalSecondSelectedCentralFixedResiduePlaneSignedHigherZero
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSecondSelectedCentralFixedResiduePlaneSignedHOneDimension
open BiranII.OriginalCentralHigherZeroIff EPIShared.NativeOriginalSignedPlaneHigherZero
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def signedHigherDegreeRange (D : ℤ) : Prop := -2 ≤ D

def ActualCentralPlaneHigherZero {X : Scheme.{u}} (M : X.Modules) : Prop :=
  ∀ n : ℕ, Subsingleton (Cohomology M (n+2))

theorem actual_native_central_signed_plane_higher_zero
    (k : Type u) [Field k] (D : ℤ) (hD : -2 ≤ D) {X : Scheme.{u}} (M : X.Modules)
    (h : CentralHigherZeroIff M (signedPlaneLine k D)) :
    ActualCentralPlaneHigherZero M := by
  intro n
  exact (h n).mpr (actual_original_signed_plane_higher_zero k D hD n)

end
end BiranII.OriginalSecondSelectedCentralFixedResiduePlaneSignedHigherZero

namespace BiranII.OriginalSecondSelectedCentralFixedResiduePlaneSignedHigherZero
open Lean Lean.Meta Lean.Elab Command
open BiranII.OriginalSecondSelectedCentralFixedResiduePlaneSignedHOneDimension
set_option autoImplicit false

def exactPlaneHigherOperandDefs : CoreM (Array Expr) := do
  let defs ← originalPlaneOperandDefs
  let .defnInfo d ← getConstInfo ``signedHigherDegreeRange
    | throwError "Expected signed plane degree range"
  let .defnInfo z ← getConstInfo ``ActualCentralPlaneHigherZero
    | throwError "Expected native central higher predicate"
  unless defs.size == 3 && d.levelParams.isEmpty && z.levelParams == [`u] do
    throwError "Native signed higher operand definitions differ"
  return defs ++ #[d.value,z.value]

private def atHigherPlaneIndex (ops : Array Expr) (n : Nat) : Option Expr :=
  match n with
  | 4 => some ops[0]!
  | 5 => some ops[1]!
  | 23 => some ops[2]!
  | 24 => some ops[3]!
  | 43 => some ops[4]!
  | 44 => some ops[5]!
  | _ => none

/-- Same actual original 54/46 geometry. Six plane operands are supplied
  by the already checked original coordinate plane helpers; no HOne
  or extra geometric condition. D and its exact signed range are added.
  `rawAudit` independently selects the left native vanishing term
  from the already raw audited general-Y higher iff theorem. -/
partial def specializeOriginalHigherPlane
    (defs : Array Expr) (ty proof : Expr) (n nl : Nat) (ops : Array Expr)
    (rawAudit : Bool) : Option (Expr × Expr) := do
  if n == 4 && ops.isEmpty then
    unless defs.size == 5 do none
    let k := mkBVar 5
    let f := mkBVar 3
    let D := mkBVar 1
    let hD := mkBVar 0
    let lv := [Level.param `u]
    let hDom := defs[3]!.beta #[mkBVar 0]
    let actualOps := #[
      defs[0]!.beta #[k,f], defs[1]!.beta #[k,f],
      mkApp2 (Lean.mkConst ``signedPlaneSeparated lv) k f,
      mkApp2 (Lean.mkConst ``signedPlaneIntegral lv) k f,
      defs[2]!.beta #[k,f,D],
      mkApp3 (Lean.mkConst ``signedPlaneLineFrames lv) k f D,
      k,f,D,hD]
    let (t,p) ← specializeOriginalHigherPlane defs (ty.liftLooseBVars 0 2)
      (proof.liftLooseBVars 0 2) n nl actualOps rawAudit
    return (.forallE `D (Lean.mkConst ``Int) (.forallE `hD hDom t .default) .default,
      .lam `D (Lean.mkConst ``Int) (.lam `hD hDom p .default) .default)
  if let .mdata _ b := ty then
    return ← specializeOriginalHigherPlane defs b proof n nl ops rawAudit
  if n == 54 && nl == 46 && ops.size == 10 then
    if rawAudit then
      let .forallE m dom body bi := ty | none
      unless body.isAppOfArity ``Iff 2 do none
      let lhs := body.getAppArgs[0]!
      unless lhs.isAppOfArity ``Subsingleton 1 do none
      return (.forallE m dom lhs bi,proof)
    else
      unless ty.isAppOfArity ``BiranII.OriginalCentralHigherZeroIff.CentralHigherZeroIff 4 do none
      let as := ty.getAppArgs
      let t := mkAppN (Lean.mkConst ``ActualCentralPlaneHigherZero [Level.param `u]) #[as[0]!,as[2]!]
      let p := mkAppN (Lean.mkConst ``actual_native_central_signed_plane_higher_zero [Level.param `u])
        #[ops[6]!,ops[7]!,ops[8]!,ops[9]!,as[0]!,as[2]!,proof]
      return (t,p)
  match ty with
  | .forallE m dom b bi =>
      if !ops.isEmpty then
        if let some a := atHigherPlaneIndex ops n then
          return ← specializeOriginalHigherPlane defs (b.instantiate1 a) (mkApp proof a) (n+1) nl ops rawAudit
      let (t,p) ← specializeOriginalHigherPlane defs b (.app (proof.liftLooseBVars 0 1) (.bvar 0))
        (n+1) nl (ops.map fun e => e.liftLooseBVars 0 1) rawAudit
      return (.forallE m dom t bi, .lam m dom p bi)
  | .letE m dom val b nd =>
      let (t,p) ← specializeOriginalHigherPlane defs b (proof.liftLooseBVars 0 1)
        n (nl+1) (ops.map fun e => e.liftLooseBVars 0 1) rawAudit
      return (.letE m dom val t nd, .letE m dom val p false)
  | .mdata _ b => specializeOriginalHigherPlane defs b proof n nl ops rawAudit
  | _ => none

set_option maxRecDepth 4096 in
run_cmd do
  let held := ``BiranII.OriginalSecondSelectedCentralFixedResidueHigherZeroIff.actual_original_second_selected_central_higher_zero_iff_on_residue
  let c ← getConstInfo held
  unless c.levelParams == [`u,`w,`w'] do throwError "Original central higher native universes differ"
  let defs ← liftCoreM exactPlaneHigherOperandDefs
  let some (t,p) := specializeOriginalHigherPlane defs c.type
      (Lean.mkConst held (c.levelParams.map Level.param)) 0 0 #[] false
    | throwError "Original actual central higher 54-forall plane specialization spine differs"
  unless !t.hasLooseBVars && !p.hasLooseBVars && !t.hasFVar && !p.hasFVar && !t.hasMVar && !p.hasMVar do
    throwError "Original signed plane higher proposition/application not closed"
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalSecondSelectedCentralFixedResiduePlaneSignedHigherZero.actual_original_second_selected_central_plane_signed_higher_zero_on_residue
    levelParams := c.levelParams, type := t, value := p })

end BiranII.OriginalSecondSelectedCentralFixedResiduePlaneSignedHigherZero
