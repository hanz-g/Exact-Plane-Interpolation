import EPIPaperISexticOriginalCobleActualRawRangeBoxApplication
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096

run_cmd
  liftTermElabM do
    let (ls,t,_) ← actualRawRangeBoxApplicationTypeProof
    let n := ``original_actual_W_raw_box_application
    let info ← getConstInfo n
    unless info.levelParams==ls && info.type==t do throwError "wrong exact raw source application type"
    Lean.addDecl (.thmDecl {
      name := `EPIPaperISexticProj.E0AlgebraicSpecialization.literal_original_actual_W_raw_box_application,
      levelParams := ls, type := t, value := mkConst n (ls.map Level.param)
    })
end EPIPaperISexticProj.E0AlgebraicSpecialization
