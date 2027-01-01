import EPIPaperISexticOriginalCobleActualEiCanonicalPrescribedTopPointwiseReadback
import EPIPaperISexticOriginalCobleActualEiCanonicalPrescribedTopWithLocalFactorExistsLiteral
import Lean.Elab.Command

/-! Independent actual original literal variable supplier's own
    external telescope and pointwise coefficient equality, not the new
    main theorem's type. Same elimination of Prop-only witnesses and
    same native field residue with the supplied actual hV. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Lean.Meta Lean.Elab.Command
run_cmd
  liftTermElabM do
    let parent := ``literal_original_coble_actual_Ei_canonical_prescribed_top_with_local_factor_exists
    let supplier ← getConstInfo parent
    let some (ty,pf) ← Stage18NativeTopPointwise.buildPointwise supplier parent
      | throwError "exact actual pointwise variable native extraction failed closed"
    Lean.addDecl (.thmDecl {
      name := `EPIPaperISexticProj.E0AlgebraicSpecialization.literal_original_coble_actual_Ei_canonical_prescribed_top_pointwise_readback,
      levelParams := supplier.levelParams, type := ty, value := pf
    })

end EPIPaperISexticProj.E0AlgebraicSpecialization
