import EPIPaperISexticOriginalCobleActualRawRangeArcAliasIdentities
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096

run_cmd
  liftTermElabM do
    admitActualRawRangeAlias 1 false
    admitActualRawRangeAlias 1 true

end EPIPaperISexticProj.E0AlgebraicSpecialization
