import EPIPaperISexticOriginalCobleDVRFirstPhysicalProductKernelPremiseA
import EPIPaperISexticOriginalCobleDVRFirstPhysicalProductKernelPremiseB
import Lean.Elab.Command

/-! Use the literal raw operands of the already checked actual
plane-square hN. The separate actual A/B kernel premises remain
available in the original representation; the only new work is
transport of those exact proofs between definitionally equal native
module/frame presentations. No new geometric assertion here. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame
set_option autoImplicit false
set_option maxRecDepth 4096

private partial def squareZeta (e : Expr) : Expr :=
  match e with
  | .letE _ _ v b _ => squareZeta (b.instantiate1 v)
  | _ => e

private def squareApplyType (t : Expr) (xs : Array Expr) : MetaM Expr :=
  xs.foldlM (fun b x => do
    let .forallE _ _ body _ := squareZeta b |
      throwError "wrong literal actual hN argument telescope"
    pure (body.instantiate1 x)) t

def withActualFirstOldPhysicalSquareKernelData
    (k : ActualFirstOldPhysicalKernelData → Lean.Elab.Term.TermElabM Unit) :
    Lean.Elab.Term.TermElabM Unit := do
  withActualFirstOldPhysicalKernelData fun D => do
    let .const n us := D.hn.getAppFn | throwError "wrong strict actual square theorem head"
    let info ← getConstInfo n
    let ty ← squareApplyType (info.type.instantiateLevelParams info.levelParams us) D.hn.getAppArgs
    let some (_,l,r) := (squareZeta ty).eq? | throwError "actual hN must be equality"
    let lsec := l.getAppArgs.back!
    let lhsFrame := lsec.getAppArgs.back!
    let rightArgs := r.getAppArgs
    let rsec := rightArgs.back!
    unless lsec.getAppFn.isConstOf ``ambientCompatibleFrameSection &&
        lhsFrame.getAppFn.isConstOf ``pullbackOpenFrame &&
        lhsFrame.getAppNumArgs == 6 &&
        r.getAppFn.isConstOf ``HSMul.hSMul &&
        rsec.getAppFn.isConstOf ``ambientCompatibleFrameSection &&
        rsec.getAppNumArgs == 4 do
      throwError "wrong actual outer square native frame/scalar"
    let la := lhsFrame.getAppArgs
    let ra := rsec.getAppArgs
    let actualScalar := rightArgs[rightArgs.size-2]!
    unless la[0]! == D.operands[0]! && la[1]! == D.operands[1]! &&
        la[2]! == D.operands[2]! && actualScalar == D.operands[16]! do
      throwError "actual square input would change original schemes, inclusion or common scalar"
    -- Keep the original two ideals and physical marked product frames.
    -- Only the ambient M/N, U, c and k are read directly from the
    -- literal actual hN equation instead of their named aliases.
    let fixed := #[la[0]!,la[1]!,la[2]!,D.operands[3]!,D.operands[4]!,la[4]!,ra[1]!]
    let dIso := D.operands[8]!
    let et ← squareApplyType D.comparisonType fixed
    let .forallE _ eDom _ eBi := squareZeta et |
      throwError "wrong actual square comparison iso type"
    withLocalDecl `e eBi eDom fun ev => do
      let heTail ← squareApplyType D.comparisonType (fixed ++ #[ev,dIso])
      let .forallE _ heDom _ heBi := squareZeta heTail |
        throwError "wrong actual square included-product commutation"
      withLocalDecl `he heBi heDom fun hv => do
        let operands := fixed ++ #[ev,dIso,hv,la[3]!,D.operands[11]!,la[5]!,
          D.operands[13]!,ra[3]!,D.operands[15]!,actualScalar]
        unless operands.size == 17 do throwError "wrong exact raw actual comparison operand count"
        let oldA := mkAppN
          (mkConst ``original_coble_actual_first_old_physical_kernel_premiseA D.levels) D.xs
        let oldB := mkAppN
          (mkConst ``original_coble_actual_first_old_physical_kernel_premiseB D.levels) D.xs
        k { D with vars := D.xs ++ #[ev,hv], operands := operands, ha := oldA, hb := oldB }

end EPIPaperISexticProj.E0AlgebraicSpecialization
