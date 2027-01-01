import EPIPaperISexticOriginalCobleActualExtendingResidueRawRangeKernelSetup

/-! The source predicate application only, with exactly its own
checked literal raw operand. Do not compare it to the giant
other readback predicate in this declaration. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096

def actualRawRangeWeightApplicationTypeProof :
    Lean.Elab.Term.TermElabM (List Name×Expr×Expr) := do
    let D ← actualRawRangeKernelData
    let info ← getConstInfo ``original_Coble_actual_extending_residue_polynomial_on_representative
    let tel := info.type
    let n := 7
    unless !(D.rawWeightProp.hasLooseBVar 1) && !(D.rawWeightProp.hasLooseBVar 2) &&
        !(D.hw.hasLooseBVar 1) && !(D.hw.hasLooseBVar 2) do
      throwError "raw weight depends on irrelevant box parameters"
    let prop := D.rawWeightProp.lowerLooseBVars 3 2
    let proof := D.hw.lowerLooseBVars 3 2
    let some type := actualRawRangeCloseAs false n tel prop | throwError "raw application type closure"
    let some value := actualRawRangeCloseAs true n tel proof | throwError "raw application proof closure"
    return (D.levelNames,type,value)

run_cmd
  liftTermElabM do
    let (ls,t,v) ← actualRawRangeWeightApplicationTypeProof
    Lean.addDecl (.thmDecl {
      name := `EPIPaperISexticProj.E0AlgebraicSpecialization.original_actual_W_raw_weight_application,
      levelParams := ls, type := t, value := v
    })

end EPIPaperISexticProj.E0AlgebraicSpecialization
