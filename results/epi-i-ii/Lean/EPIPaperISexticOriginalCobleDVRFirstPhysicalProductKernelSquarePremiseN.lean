import EPIPaperISexticOriginalCobleDVRFirstPhysicalProductKernelSquareSetup
import Lean.Elab.Command
/-! Check the original actual hN directly on its own literal native ambient module and frame operands. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
run_cmd
  liftTermElabM do
    withActualFirstOldPhysicalSquareKernelData fun D => do
      let dom ← actualFirstOldPhysicalPremiseType D 2
      let proof := actualFirstOldPhysicalPremiseProof D 2
      unless D.xs.size == 16 && D.vars.size == 18 &&
          !D.vars[16]!.occurs dom && !D.vars[17]!.occurs dom do
        throwError "square premise incorrectly depends on comparison e/he"
      let type ← actualFirstOldPhysicalClose false D.xs dom
      let value ← actualFirstOldPhysicalClose true D.xs proof
      Lean.addDecl (.thmDecl {
        name := `EPIPaperISexticProj.E0AlgebraicSpecialization.original_coble_actual_first_old_physical_square_kernel_premiseN
        levelParams := D.levelNames
        type := type
        value := value
      })
end EPIPaperISexticProj.E0AlgebraicSpecialization
