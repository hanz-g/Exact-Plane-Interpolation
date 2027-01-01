import EPIPaperISexticOriginalCobleActualExtendingResidueRawRangeBoxPremise
import EPIPaperISexticOriginalCobleActualExtendingResidueRawRangeWeightPremise
import Lean.Elab.Command
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
run_cmd
  liftTermElabM do
    let D ← actualRawRangeKernelData
    let hb := mkAppN (mkConst ``original_Coble_actual_extending_residue_raw_box_premise D.us) D.fullArgs
    let hw := mkAppN (mkConst ``original_Coble_actual_extending_residue_raw_weight_premise D.us) D.fullArgs
    let sp := mkAppN (mkConst ``original_Coble_old_weighted_space_mem_of_box_and_divisibilities D.us)
      (D.baseArgs ++ #[hb,hw])
    let some type := actualRawRangeCloseAs false 9 D.tel D.rawMemberProp | throwError "wrong actual premise type closure"
    let some value := actualRawRangeCloseAs true 9 D.tel sp | throwError "wrong actual premise proof closure"
    Lean.addDecl (.thmDecl {
      name := `EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_actual_extending_raw_representative_mem
      levelParams := D.levelNames
      type := type
      value := value
    })
end EPIPaperISexticProj.E0AlgebraicSpecialization
