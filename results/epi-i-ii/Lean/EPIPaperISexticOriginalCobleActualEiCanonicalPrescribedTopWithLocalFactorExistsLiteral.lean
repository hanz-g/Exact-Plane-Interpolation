import EPIPaperISexticOriginalCobleActualEiCanonicalPrescribedTopWithLocalFactorExistsLiteralData
import Lean.Elab.Command
import Lean.Util.FoldConsts
import Lean.Util.ReplaceExpr

/-! Independent exact original native top/residue. Independently full Data plus 26 exact alias
checks and constructor-by-constructor reconstruction of all 20 native binders, local lets and
full result. At an already checked proof proposition only, explicit beta/eta and
proposition-checked proof normalization are allowed. The final kernel theorem checks this
reconstructed independent type, avoiding whole raw private-alias conversion. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Lean.Meta Lean.Elab.Command

private def auditAliases : Array Name := #[`EPIPaperISexticProj.E0AlgebraicSpecialization.v, `EPIPaperISexticProj.E0AlgebraicSpecialization.A₀, `EPIPaperISexticProj.E0AlgebraicSpecialization.Q, `EPIPaperISexticProj.E0AlgebraicSpecialization.U, `EPIPaperISexticProj.E0AlgebraicSpecialization.Y₀, `EPIPaperISexticProj.E0AlgebraicSpecialization.F₀, `EPIPaperISexticProj.E0AlgebraicSpecialization.T₁, `EPIPaperISexticProj.E0AlgebraicSpecialization.C₀, `EPIPaperISexticProj.E0AlgebraicSpecialization.j, `EPIPaperISexticProj.E0AlgebraicSpecialization.u, `EPIPaperISexticProj.E0AlgebraicSpecialization.A, `EPIPaperISexticProj.E0AlgebraicSpecialization.B₀, `EPIPaperISexticProj.E0AlgebraicSpecialization.AW, `EPIPaperISexticProj.E0AlgebraicSpecialization.p₀, `EPIPaperISexticProj.E0AlgebraicSpecialization.P₀, `EPIPaperISexticProj.E0AlgebraicSpecialization.H, `EPIPaperISexticProj.E0AlgebraicSpecialization.L, `EPIPaperISexticProj.E0AlgebraicSpecialization.T, `EPIPaperISexticProj.E0AlgebraicSpecialization.hT₁, `EPIPaperISexticProj.E0AlgebraicSpecialization.fE, `EPIPaperISexticProj.E0AlgebraicSpecialization.C, `EPIPaperISexticProj.E0AlgebraicSpecialization.idx, `EPIPaperISexticProj.E0AlgebraicSpecialization.a, `EPIPaperISexticProj.E0AlgebraicSpecialization.pt, `EPIPaperISexticProj.E0AlgebraicSpecialization.Hb, `EPIPaperISexticProj.E0AlgebraicSpecialization.ell]

/-- Only the twenty-six literal private aliases may be renamed, and metadata is ignored.
    Only identical audited alias bodies and exact proposition proof irrelevance are allowed. -/
private partial def auditRename (pairs : Array (Name × Name)) (e : Expr) : Expr :=
  e.replace fun x =>
    match x with
    | .mdata _ z => some (auditRename pairs z)
    | .const n us =>
      match pairs.find? (fun p => p.1 == n) with
      | some p => some (.const p.2 us)
      | none => none
    | _ => none

private def auditForalls : Nat → Expr → Option Expr
  | 0, e => some e
  | n+1, .lam nm dom body bi => do
      let ret ← auditForalls n body
      pure (.forallE nm dom ret bi)
  | _, _ => none

/-- Only try proof irrelevance on terms whose head is a checked theorem or
    a local binder. No conversion checking of any geometric operand. -/
private def auditProofHead (e : Expr) : MetaM Bool := do
  match e.getAppFn with
  | .const n _ =>
    match ← getConstInfo n with
    | .thmInfo _ => pure true
    | _ => pure false
  | .fvar _ => pure true
  | _ => pure false

/-- Reconstruct the *independent* expression one constructor at a time.
    Only replace a proof term by its held counterpart after both have
    proposition types and those full types pass this same structural
    check. Beta/eta reduction is allowed only while checking such
    proposition types. Checked R,V,F local-let substitution is permitted.
    No conversion checking of arbitrary native geometry. Return the
    normalized independent expression, not the held proposition. This
    makes the final kernel comparison small without weakening any input. -/
private partial def auditNormalize
    (pairs : Array (Name × Name)) (fuel : Nat) (path : String) (a b : Expr) : MetaM (Option Expr) := do
  if a == b then return some a
  if fuel == 0 then
    return none
  let n := fuel - 1
  if path.contains ".maximalProofType" then
    let aa := a.headBeta.eta
    let bb := b.headBeta.eta
    if aa != a || bb != b then
      return ← auditNormalize pairs n (path ++ ".checkedProofBetaEta") aa bb
  if let .fvar f := a then
    if let some d := (← getLCtx).find? f then
      if #[`R, `V, `F].contains d.userName then
        if let some v := d.value? then
          return ← auditNormalize pairs n (path ++ ".leftLocalLetValue") (auditRename pairs v) b
  if let .fvar f := b then
    if let some d := (← getLCtx).find? f then
      if #[`R, `V, `F].contains d.userName then
        if let some v := d.value? then
          return ← auditNormalize pairs n (path ++ ".rightLocalLetValue") a (auditRename pairs v)
  if (← auditProofHead a) || (← auditProofHead b) then
    let ta ← inferType a
    let tb ← inferType b
    if (← isProp ta) && (← isProp tb) then
      -- Return a proof only after both entire inferred propositions pass.
      let some _ ← auditNormalize pairs n (path ++ ".maximalProofType")
        (auditRename pairs ta) (auditRename pairs tb) | return none
      return some b
  match a, b with
  | .forallE nm da ba bi, .forallE _ db bb bj =>
    if bi != bj then
      return none
    let some d ← auditNormalize pairs n (path ++ ".forallDomain") da db | return none
    withLocalDecl nm bi d fun x => do
      let some body ← auditNormalize pairs n (path ++ ".forallBody") (ba.instantiate1 x) (bb.instantiate1 x) | return none
      pure (some (.forallE nm d (body.abstract #[x]) bi))
  | .lam nm da ba bi, .lam _ db bb bj =>
    if bi != bj then
      return none
    let some d ← auditNormalize pairs n (path ++ ".lambdaDomain") da db | return none
    withLocalDecl nm bi d fun x => do
      let some body ← auditNormalize pairs n (path ++ ".lambdaBody") (ba.instantiate1 x) (bb.instantiate1 x) | return none
      pure (some (.lam nm d (body.abstract #[x]) bi))
  | .letE nm da va ba nd, .letE _ db vb bb _ =>
    let some d ← auditNormalize pairs n (path ++ ".letType") da db | return none
    let some v ← auditNormalize pairs n (path ++ ".letValue") va vb | return none
    withLetDecl nm d v fun x => do
      let some body ← auditNormalize pairs n (path ++ ".letBody") (ba.instantiate1 x) (bb.instantiate1 x) | return none
      pure (some (.letE nm d v (body.abstract #[x]) nd))
  | .app fa xa, .app fb xb =>
    let some fn ← auditNormalize pairs n (path ++ ".appFn") fa fb | return none
    let some arg ← auditNormalize pairs n (path ++ ".appArg") xa xb | return none
    pure (some (.app fn arg))
  | .proj na ia xa, .proj nb ib xb =>
    if na != nb || ia != ib then
      return none
    let some x ← auditNormalize pairs n (path ++ ".projArg") xa xb | return none
    pure (some (.proj na ia x))
  | _, _ =>
    return none


run_cmd
  liftTermElabM do
    let held ← getConstInfo ``original_coble_actual_Ei_canonical_prescribed_top_with_local_factor_exists
    let lit ← getConstInfo ``stage18CheckedCanonicalPrescribedTopWithLocalFactorExists
    let some litValue := lit.value? | throwError "actual independent literal is not a definition"
    let oldMod : Name := `EPIPaperISexticOriginalCobleActualEiCanonicalPrescribedTopFromNativeOpen
    let newMod : Name := `EPIPaperISexticOriginalCobleActualEiCanonicalPrescribedTopWithLocalFactorExistsLiteralData
    let auditMod : Name := `EPIPaperISexticOriginalCobleActualEiCanonicalPrescribedTopWithLocalFactorExistsLiteral
    let env ← getEnv
    unless (env.getModuleIdxFor? held.name).map (fun i => env.header.moduleNames[i.toNat]!) == some `EPIPaperISexticOriginalCobleActualEiCanonicalPrescribedTopWithLocalFactorExists &&
        (env.getModuleIdxFor? lit.name).map (fun i => env.header.moduleNames[i.toNat]!) == some newMod do
      throwError "held or independent witness module identity differs"
    unless env.mainModule == auditMod do throwError "independent audit module identity differs"
    let pairs := auditAliases.map fun nm =>
      (Lean.mkPrivateNameCore newMod nm, Lean.mkPrivateNameCore oldMod nm)
    for (newName, oldName) in pairs do
      let a ← getConstInfo newName
      let b ← getConstInfo oldName
      let some av := a.value? | throwError "not an independent literal alias: {newName}"
      let some bv := b.value? | throwError "not a held original alias: {oldName}"
      unless a.levelParams == b.levelParams do
        throwError "literal alias universe parameters differ: {newName}"
      let some _ ← auditNormalize pairs 256 "aliasType" (auditRename pairs a.type) (auditRename #[] b.type)
        | throwError "Independent literal alias type differs: {newName}"
      let some _ ← auditNormalize pairs 256 "aliasBody" (auditRename pairs av) (auditRename #[] bv)
        | throwError "Independent literal alias body differs: {newName}"
    unless lit.levelParams == held.levelParams do
      throwError "original universe telescope differs"
    let some expected := auditForalls 20 litValue | throwError "not the original 20-binder literal telescope"
    let actualExpected := auditRename pairs expected
    let exactHeld := auditRename #[] held.type
    let some normalized ← auditNormalize pairs 256 "fullLiteral" actualExpected exactHeld
      | throwError "Independent complete variable branch top/denominator literal structural mismatch (see exact path above)"
    Lean.addDecl (.thmDecl {
      name := `EPIPaperISexticProj.E0AlgebraicSpecialization.literal_original_coble_actual_Ei_canonical_prescribed_top_with_local_factor_exists,
      levelParams := held.levelParams,
      type := normalized,
      value := mkConst ``original_coble_actual_Ei_canonical_prescribed_top_with_local_factor_exists (held.levelParams.map Level.param)
    })

end EPIPaperISexticProj.E0AlgebraicSpecialization
