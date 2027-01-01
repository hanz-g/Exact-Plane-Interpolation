import EPIPaperISexticOriginalCobleActualManuscriptRankPairOperandSetup
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
run_cmd
  liftTermElabM do
    admitActualNamedRankPairAlias 0
    admitActualNamedRankPairAlias 1

end EPIPaperISexticProj.E0AlgebraicSpecialization
