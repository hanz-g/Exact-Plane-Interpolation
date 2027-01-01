import EPIPaperISexticOriginalCobleDVRFirstPhysicalProductKernelSetup
import Lean.Elab.Command

/-! Separately kernel-check the exact specialized actual first included frame premise
of the final same-product comparison. Proof is precisely the strict
original hA applied to the same native original binders. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
run_cmd
  liftTermElabM do
    withActualFirstOldPhysicalKernelData fun D => do
      let dom ← actualFirstOldPhysicalPremiseType D 0
      let proof := actualFirstOldPhysicalPremiseProof D 0
      unless D.xs.size == 16 && D.vars.size == 18 &&
          !D.vars[16]!.occurs dom && !D.vars[17]!.occurs dom do
        throwError "premise incorrectly depends on e/he"
      let type ← actualFirstOldPhysicalClose false D.xs dom
      let value ← actualFirstOldPhysicalClose true D.xs proof
      Lean.addDecl (.thmDecl {
        name := `EPIPaperISexticProj.E0AlgebraicSpecialization.original_coble_actual_first_old_physical_kernel_premiseA
        levelParams := D.levelNames
        type := type
        value := value
      })
end EPIPaperISexticProj.E0AlgebraicSpecialization
