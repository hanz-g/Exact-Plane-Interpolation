import EPIPaperISexticOriginalCobleActualNamedFiniteReadbackBoxWeight
import Lean.Elab.Command
/-! Independently inspect just the immediate operands of the two
already verified raw predicates. No transport and no traversal of the
large sheaf types. Exact typed theorem aliases, normally checked. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPI.ProductTwistCoefficientBox EPIPaperI.CobleWBranchSeries
set_option autoImplicit false
set_option maxRecDepth 4096

private def checkedActualRawQ (d : ℕ) := d/6

private def verifyActualRawMap (raw : Expr) (K d t : Expr) : MetaM Unit := do
  let args := raw.getAppArgs
  unless args.size≥2 do throwError "missing actual raw linear coefficient application"
  let L := args[args.size-2]!
  unless L.getAppFn.isConstOf ``originalCobleActualWPolynomialReadback && L.getAppNumArgs==8 do
    throwError "not the literal original W linear coefficient map"
  let ra := L.getAppArgs
  unless ra[0]! == K && ra[5]! == d && ra[6]! == t do
    throwError "wrong original field or d/t"

private def auditActualRawBox (xs : Array Expr) (prop : Expr) : MetaM Unit := do
  unless xs.size==9 && prop.getAppFn.isConstOf ``Membership.mem do
    throwError "not original rectangular bound telescope"
  let args := prop.getAppArgs
  let raw := args.back!
  let box := args[args.size-2]!
  unless raw.getAppArgs.back! == xs[8]! do throwError "wrong actual W Hom"
  verifyActualRawMap raw xs[0]! xs[4]! xs[5]!
  unless box.getAppFn.isConstOf ``coefficientBox && box.getAppNumArgs==4 do
    throwError "missing literal rectangular coefficient box"
  let bs := box.getAppArgs
  unless bs[0]! == xs[0]! && bs[2]! == xs[6]! &&
      (← isDefEq bs[3]! (mkApp (mkConst ``checkedActualRawQ) xs[4]!)) do
    throwError "wrong original field/h/d/6 rectangular bound"

private def auditActualRawWeight (xs : Array Expr) (prop : Expr) : MetaM Unit := do
  unless xs.size==8 && prop.getAppFn.isConstOf ``Dvd.dvd do
    throwError "not the exact actual branch weight predicate"
  let args := prop.getAppArgs
  let w := args[args.size-2]!
  let b := args.back!
  unless w.getAppFn.isConstOf ``HPow.hPow && w.getAppArgs.back! == xs[5]! do
    throwError "wrong original weight t"
  let bs := b.getAppArgs
  let bm := bs[bs.size-2]!
  let raw := bs.back!
  unless bm.getAppFn.isConstOf ``branchSeriesMap && bm.getAppNumArgs==3 &&
      bm.getAppArgs.back!.getAppFn.isConstOf ``originalCobleEulerAllBranchParameter &&
      bm.getAppArgs.back!.getAppArgs.back! == xs[7]! do
    throwError "wrong literal original branch series or branch label"
  verifyActualRawMap raw xs[0]! xs[4]! xs[5]!
  unless raw.getAppArgs.back!.getAppArgs.back! == xs[6]! do
    throwError "wrong actual extending representative"

run_cmd
  liftTermElabM do
    let n := ``original_Coble_actual_named_finite_readback_box
    let info ← getConstInfo n
    forallTelescope info.type fun xs prop => auditActualRawBox xs prop
    Lean.addDecl (.thmDecl {
      name := `EPIPaperISexticProj.E0AlgebraicSpecialization.literal_held_actual_finite_readback_box_raw
      levelParams := info.levelParams
      type := info.type
      value := mkConst n (info.levelParams.map Level.param)
    })

run_cmd
  liftTermElabM do
    let n := ``original_Coble_actual_named_extending_readback_weight
    let info ← getConstInfo n
    forallTelescope info.type fun xs prop => auditActualRawWeight xs prop
    Lean.addDecl (.thmDecl {
      name := `EPIPaperISexticProj.E0AlgebraicSpecialization.literal_held_actual_extending_readback_weight_raw
      levelParams := info.levelParams
      type := info.type
      value := mkConst n (info.levelParams.map Level.param)
    })
end EPIPaperISexticProj.E0AlgebraicSpecialization
