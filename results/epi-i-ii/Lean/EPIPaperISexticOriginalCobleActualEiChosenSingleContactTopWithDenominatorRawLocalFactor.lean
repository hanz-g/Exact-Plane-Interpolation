import EPIPaperISexticOriginalCobleActualEiCanonicalPrescribedTopWithLocalFactorExists
import EPIPaperISexticOriginalCobleActualEiPhysicalPairGlobalData
import Lean.Elab.Command

/-! Actual native chosen local factor *operand* of the strict raw variable supplier. No fixed-G
surface theorem or independent giant Data. Its complete actual external local telescope comes
from the genuine original local-factor theorem. Reordering only G before i is checked by actual
closed kernel expressions. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Lean.Meta Lean.Elab.Command
namespace Stage18ChosenRawNative

def checkFields (env : Environment) : Bool :=
  let g := Lean.getStructureFields env ``OriginalCobleActualEulerPhysicalCommonData
  let r := Lean.getStructureFields env ``OriginalCobleActualEiCofinalBranchRefinement
  let dg := Lean.getStructureFields env ``OriginalCobleEiPhysicalPairGlobalData
  g.extract 0 5 == #[`e,`he,`x,`hx,`hu] &&
    r[0]? == some `r && dg.extract 0 3 == #[`extending,`coeff,`lift_mem]

def peelRawPi : Nat → Expr → Option Expr
  | 0, e => some e
  | n+1, .forallE _ _ body _ => peelRawPi n body
  | _, _ => none

def chosenOrder (xs : Array Expr) : Array Expr :=
  xs.extract 0 4 ++ #[xs[7]!,xs[4]!,xs[5]!,xs[6]!,xs[8]!,xs[9]!,xs[10]!,xs[11]!]

-- External xs order: K, instances, G, i, d, t, b, r, hr, hw.
def suppliedPrefix (xs : Array Expr) : Array Expr :=
  let G := xs[4]!
  let gp := fun j => Expr.proj ``OriginalCobleActualEulerPhysicalCommonData j G
  #[xs[0]!,xs[1]!,xs[2]!,xs[3]!,xs[5]!,xs[6]!,xs[7]!,xs[8]!,
    gp 2,gp 3,gp 4,gp 0,gp 1,xs[9]!]

-- These placeholders must not occur in the hLoc domain after substitution.
-- Reject every expression containing a remaining free variable.
def unusedOperand (j : Nat) : Expr :=
  .fvar ⟨Name.num `stage18RawUnusedOperand j⟩

def closeRaw (lam : Bool) (xs : Array Expr) (body : Expr) : MetaM Expr := do
  let mut ret := body
  for x in xs.reverse do
    let d ← x.fvarId!.getDecl
    let nm := if d.userName == `k then `i else d.userName
    let z := ret.abstract #[x]
    ret := if lam then .lam nm d.type z d.binderInfo
      else .forallE nm d.type z d.binderInfo
  pure ret

end Stage18ChosenRawNative

open Stage18ChosenRawNative
run_cmd
  liftTermElabM do
    let supplier ← getConstInfo ``original_coble_actual_Ei_canonical_prescribed_top_with_local_factor_exists
    let factors ← getConstInfo ``original_coble_actual_Ei_physical_contact_local_factors
    unless supplier.levelParams == factors.levelParams do
      throwError "actual supplier/local factor universe telescope differs"
    unless checkFields (← getEnv) do throwError "actual G, r or Dg projection field order differs"
    forallTelescope factors.type fun xs _ => do
      unless xs.size == 12 do throwError "expected exact actual local-factor 12-binder telescope"
      let names : Array Name := #[`k,`d,`t,`G,`b,`r,`hr,`hw]
      for j in [:names.size] do
        let decl ← xs[j+4]!.fvarId!.getDecl
        unless decl.userName == names[j]! do throwError "original local-factor binder {j+4} differs"
      let outer := chosenOrder xs
      let args := suppliedPrefix outer ++ #[unusedOperand 0,unusedOperand 1,unusedOperand 2,unusedOperand 3,unusedOperand 4]
      let some (.forallE nm dom _ _) := peelRawPi 19 supplier.type
        | throwError "exact supplier final hLoc binder missing"
      unless nm == `hLoc do throwError "actual native supplier last binder not hLoc"
      let localTy := dom.instantiateRev args
      let proof := mkAppN (mkConst ``original_coble_actual_Ei_physical_contact_local_factors (factors.levelParams.map Level.param)) xs
      let ty ← closeRaw false outer localTy
      let pf ← closeRaw true outer proof
      unless !ty.hasFVar && !pf.hasFVar && !ty.hasLooseBVars && !pf.hasLooseBVars do
        throwError "hLoc depends on a nonlocal omitted argument"
      Lean.addDecl (.thmDecl {
        name := `EPIPaperISexticProj.E0AlgebraicSpecialization.original_coble_actual_Ei_chosen_single_contact_top_raw_local_factor_operand,
        levelParams := factors.levelParams, type := ty, value := pf
      })

end EPIPaperISexticProj.E0AlgebraicSpecialization
