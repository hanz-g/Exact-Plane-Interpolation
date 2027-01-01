import EPIPaperISexticOriginalCobleActualRawRangeArcAliasIdentities
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096

run_cmd
  liftTermElabM do
    admitActualRawRangeAlias 2 false
    admitActualRawRangeAlias 2 true

end EPIPaperISexticProj.E0AlgebraicSpecialization
