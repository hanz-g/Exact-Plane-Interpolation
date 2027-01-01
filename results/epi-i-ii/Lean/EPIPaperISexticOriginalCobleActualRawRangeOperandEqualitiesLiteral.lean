import EPIPaperISexticOriginalCobleActualRawRangeOperandEqualities
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
run_cmd
  liftTermElabM do
    for b in [false,true] do
      let (n,ls,t,_) ← actualRawRangeOperandEqualityTypeProof b
      let info ← getConstInfo n
      unless info.type==t && info.levelParams==ls do throwError "wrong exact actual operand equality type"
      Lean.addDecl (.thmDecl {
        name := Name.str `EPIPaperISexticProj.E0AlgebraicSpecialization ("literal_"++n.getString!),
        levelParams := ls,type := t,value := mkConst n (ls.map Level.param)
      })
end EPIPaperISexticProj.E0AlgebraicSpecialization
