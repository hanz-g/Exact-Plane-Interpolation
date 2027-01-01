import EPIPaperISexticOriginalCobleActualExtendingResidueRawRangeRawMembership
import Lean.Elab.Command
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
run_cmd
  liftTermElabM do
    let D ← actualRawRangeKernelData
    let pfn := D.rawMemberProp.appFn!
    let newProp := mkApp pfn D.leftPoly
    let hc := mkAppN (mkConst ``congrArg [D.eqLevel,.succ .zero])
      #[D.T,mkSort .zero,D.leftPoly,D.rawPoly,pfn,D.hq]
    let sp := mkAppN (mkConst ``original_Coble_actual_extending_raw_representative_mem D.us) D.fullArgs
    let proof := mkAppN (mkConst ``Eq.mpr [.zero]) #[newProp,D.rawMemberProp,hc,sp]
    let some type := actualRawRangeCloseAs false 9 D.tel newProp | throwError "wrong actual premise type closure"
    let some value := actualRawRangeCloseAs true 9 D.tel proof | throwError "wrong actual premise proof closure"
    Lean.addDecl (.thmDecl {
      name := `EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_actual_extending_residue_raw_range
      levelParams := D.levelNames
      type := type
      value := value
    })
end EPIPaperISexticProj.E0AlgebraicSpecialization
