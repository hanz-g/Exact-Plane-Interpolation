import EPIPaperISexticOriginalCobleActualWAmbientSignedGeneratorScalarOldAliasRawJoin
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
/-! Express the old generator theorem using the Data aliases. It remains to compare the domains
of the binders. -/
run_cmd
  liftTermElabM do
    let D ← stage11OldAliasData
    let t ← stage11OldAliasExactType true
    let raw ← stage11OldAliasExactType false
    let c ← getConstInfo ``Stage11SignedNative.actual_stage11_old_generator_value_on_held_domain
    unless c.type == raw && c.levelParams == D.levelNames do throwError "actual held Stage11 alias theorem"
    Lean.addDecl (.thmDecl {
      name := `EPIPaperISexticProj.E0AlgebraicSpecialization.Stage11SignedNative.actual_stage11_old_generator_value,
      levelParams := D.levelNames,type := t,
      value := mkConst ``Stage11SignedNative.actual_stage11_old_generator_value_on_held_domain D.us })
end EPIPaperISexticProj.E0AlgebraicSpecialization
