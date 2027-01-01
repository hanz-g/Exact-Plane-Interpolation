import EPIPaperISexticOriginalCobleActualExtendingResidueRawRangeKernelSetup

/-! The source predicate application only, with exactly its own
checked literal raw operand. Do not compare it to the giant
other readback predicate in this declaration. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096

def actualRawRangeBoxApplicationTypeProof :
    Lean.Elab.Term.TermElabM (List Name×Expr×Expr) := do
    let D ← actualRawRangeKernelData
    let tel := D.tel
    let n := 9
    let prop := D.rawBoxProp
    let proof := D.hb
    let some type := actualRawRangeCloseAs false n tel prop | throwError "raw application type closure"
    let some value := actualRawRangeCloseAs true n tel proof | throwError "raw application proof closure"
    return (D.levelNames,type,value)

run_cmd
  liftTermElabM do
    let (ls,t,v) ← actualRawRangeBoxApplicationTypeProof
    Lean.addDecl (.thmDecl {
      name := `EPIPaperISexticProj.E0AlgebraicSpecialization.original_actual_W_raw_box_application,
      levelParams := ls, type := t, value := v
    })

end EPIPaperISexticProj.E0AlgebraicSpecialization
