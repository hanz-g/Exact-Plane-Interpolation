import EPIPaperISexticOriginalCobleDVRFirstPhysicalProductKernelSquarePremiseA
import EPIPaperISexticOriginalCobleDVRFirstPhysicalProductKernelSquarePremiseB
import EPIPaperISexticOriginalCobleDVRFirstPhysicalProductKernelSquarePremiseN
import Lean.Elab.Command
/-! Exact original physical first/old product comparison using the
strict actual hN square's literal native representation and the
already checked transported actual first/old included premises. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
run_cmd
  liftTermElabM do
    withActualFirstOldPhysicalSquareKernelData fun D => do
      let hA := mkAppN (mkConst ``original_coble_actual_first_old_physical_square_kernel_premiseA D.levels) D.xs
      let hB := mkAppN (mkConst ``original_coble_actual_first_old_physical_square_kernel_premiseB D.levels) D.xs
      let hN := mkAppN (mkConst ``original_coble_actual_first_old_physical_square_kernel_premiseN D.levels) D.xs
      let proofs := #[hA,hB,hN]
      let out ← actualFirstOldPhysicalFinalType D proofs
      let val := actualFirstOldPhysicalFinalProof D proofs
      let type ← actualFirstOldPhysicalClose false D.vars out
      let value ← actualFirstOldPhysicalClose true D.vars val
      Lean.addDecl (.thmDecl {
        name := `EPIPaperISexticProj.E0AlgebraicSpecialization.original_coble_actual_first_marked_product_Xzero_frame_on_old_scalar
        levelParams := D.levelNames
        type := type
        value := value
      })
end EPIPaperISexticProj.E0AlgebraicSpecialization
