import EPIPaperISexticOriginalCobleActualWCanonicalAmbientSignedGeneratorValue
import Lean.Elab.Command
import Lean.Util.FoldConsts
import Lean.Util.ReplaceExpr
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame EPI.ActualNativePullbackSections
open EPI.ActualSignedProjPulledFrames
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev b := originalCobleDVRSecondWToBinaryGamma K (v K)
private abbrev i := originalCobleDVRSecondCentralToGlobal K (v K)
private abbrev w := originalCobleDVRSecondGlobalWToCentral K (v K)
private abbrev P (d q : ℕ) := originalCobleDVRSecondExtendingAmbient K (v K) d q
private abbrev S (d q : ℕ) := (pullback (w K)).obj ((pullback (i K)).obj (P K d q))
private abbrev n (d q : ℕ) : ℤ := ((6*d : ℕ) : ℤ) - ((40*q : ℕ) : ℤ)
private abbrev Z (K : Type u) [Field K] := (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K)
private abbrev hZ (K : Type u) [Field K] := originalCobleDVRSecondWBinaryLiteralDegreeOne K 1
/- Elaborate the proposition once to keep the private aliases consistent. -/
private def checkedCanonicalAmbientLiteral
    (d q : ℕ) (U : (Proj (grade K)).Opens)
    (hU : U ≤ Proj.basicOpen (grade K) (Z K))
    (T : (W K).Opens) (hT : T ≤ b K ⁻¹ᵁ U) : Prop :=
    let E := originalCobleDVRSecondWNativeAmbientSignedIso K (v K) d q
    let L := Proj.twistingSheaf (grade K) (n d q)
    let hTZ := hT.trans ((b K).preimage_mono hU)
    let B := originalCobleWCanonicalAmbientFrameOnPhysicalOpen K (v K) d q 1 T hTZ
    E.hom.app T (ambientCompatibleFrameSection (S K d q) T B) =
      actualNativePullSectionLE (b K) L U T hT
        (Proj.twistingSheaf.epiThinChartGenerator (n d q) (Z K) (hZ K) U hU)

open Lean Lean.Meta Lean.Elab.Command

private def auditAliases : Array Name := #[`EPIPaperISexticProj.E0AlgebraicSpecialization.v, `EPIPaperISexticProj.E0AlgebraicSpecialization.W, `EPIPaperISexticProj.E0AlgebraicSpecialization.b, `EPIPaperISexticProj.E0AlgebraicSpecialization.i, `EPIPaperISexticProj.E0AlgebraicSpecialization.w, `EPIPaperISexticProj.E0AlgebraicSpecialization.P, `EPIPaperISexticProj.E0AlgebraicSpecialization.S, `EPIPaperISexticProj.E0AlgebraicSpecialization.n, `EPIPaperISexticProj.E0AlgebraicSpecialization.Z, `EPIPaperISexticProj.E0AlgebraicSpecialization.hZ]

/-- Only the ten literal private aliases may be renamed, and metadata is ignored.
    No rewriting of a geometric expression or proof argument is allowed. -/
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

/-- Report the expression heads when the dependent types differ. -/
private def auditShape (e : Expr) : String :=
  let h := e.getAppFn
  match h with
  | .const n ls => s!"const {n} {ls} /args={e.getAppNumArgs}"
  | .sort u => s!"sort {u}"
  | .bvar i => s!"bvar {i}"
  | .fvar i => s!"fvar {i.name}"
  | .forallE n _ _ _ => s!"forall {n}"
  | .lam n _ _ _ => s!"lambda {n}"
  | .letE n _ _ _ _ => s!"let {n}"
  | .proj n i _ => s!"proj {n}.{i}"
  | .lit l => s!"literal {reprStr l}"
  | _ => "other expression head"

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

/-- Structural congruence with a strict finite depth bound. Any proof discrepancy must have
*exactly alpha-identical* inferred types and these must be propositions. No proof-relevant
conversion allowed. Same local binders are installed on both sides before inspecting proofs. -/
private partial def auditProofCongr
    (pairs : Array (Name × Name)) (fuel : Nat) (path : String) (a b : Expr) : MetaM (Option String) := do
  if a == b then return none
  let why := s!"{path}: expected {auditShape a}; held {auditShape b}"
  if fuel == 0 then return some (why ++ " (bounded structural depth exhausted)")
  let n := fuel - 1
  -- Test maximal proof applications first. Inferred types of freshly
  -- generated proof constants can themselves mention the independently
  -- declared local aliases. Rename exactly the already checked alias
  -- identities before comparing those proposition types.
  if (← auditProofHead a) || (← auditProofHead b) then
    let ta ← inferType a
    let tb ← inferType b
    if (← isProp ta) && (← isProp tb) then
      let ta' := auditRename pairs ta
      let tb' := auditRename pairs tb
      -- Compare the entire proof proposition structurally, rather than
      -- compare the (irrelevant) head or partial proof applications.
      -- Any proof operands within it still require their own exact
      -- proposition-type comparison and use the same decreasing bound.
      if let some q ← auditProofCongr pairs n (path ++ ".maximalProofType") ta' tb' then
        return some (why ++ " (different proof propositions: " ++ q ++ ")")
      return none
  match a, b with
  | .forallE nm da ba bi, .forallE _ db bb _ =>
    if let some q ← auditProofCongr pairs n (path ++ ".forallDomain") da db then return some q
    withLocalDecl nm bi da fun x =>
      auditProofCongr pairs n (path ++ ".forallBody") (ba.instantiate1 x) (bb.instantiate1 x)
  | .lam nm da ba bi, .lam _ db bb _ =>
    if let some q ← auditProofCongr pairs n (path ++ ".lambdaDomain") da db then return some q
    withLocalDecl nm bi da fun x =>
      auditProofCongr pairs n (path ++ ".lambdaBody") (ba.instantiate1 x) (bb.instantiate1 x)
  | .letE nm da va ba _, .letE _ db vb bb _ =>
    if let some q ← auditProofCongr pairs n (path ++ ".letType") da db then return some q
    if let some q ← auditProofCongr pairs n (path ++ ".letValue") va vb then return some q
    withLetDecl nm da va fun x =>
      auditProofCongr pairs n (path ++ ".letBody") (ba.instantiate1 x) (bb.instantiate1 x)
  | .app fa xa, .app fb xb =>
    if let some q ← auditProofCongr pairs n (path ++ ".appFn") fa fb then return some q
    auditProofCongr pairs n (path ++ ".appArg") xa xb
  | .proj na ia xa, .proj nb ib xb =>
    if na == nb && ia == ib then
      auditProofCongr pairs n (path ++ ".projArg") xa xb
    else pure (some why)
  | _, _ => pure (some why)

run_cmd
  liftTermElabM do
    let held ← getConstInfo ``original_Coble_actual_W_canonical_ambient_signed_generator_value
    let lit ← getConstInfo ``checkedCanonicalAmbientLiteral
    let some litValue := lit.value? | throwError "actual independent literal is not a definition"
    -- Both declarations now reside in the same flat Lean library. Check both module identities.
    let oldMod : Name := `EPIPaperISexticOriginalCobleActualWCanonicalAmbientSignedGeneratorValue
    let newMod : Name := `EPIPaperISexticOriginalCobleActualWCanonicalAmbientSignedGeneratorValueLiteral
    let env ← getEnv
    unless (env.getModuleIdxFor? held.name).map (fun i => env.header.moduleNames[i.toNat]!) == some oldMod do
      throwError "main module identity differs"
    unless env.mainModule == newMod do throwError "independent audit module identity differs"
    let mut pairs := auditAliases.map fun nm =>
      (Lean.mkPrivateNameCore newMod nm, Lean.mkPrivateNameCore oldMod nm)
    -- Fin 2 numeral elaboration in the original Z alias uses this auxiliary
    -- theorem (the same NeZero proof type), not an additional geometric alias.
    let pr := `EPIPaperISexticProj.E0AlgebraicSpecialization.Z._proof_1
    let op := Lean.mkPrivateNameCore oldMod pr
    let np := Lean.mkPrivateNameCore newMod pr
    let oi ← getConstInfo op
    let .thmInfo _ := oi | throwError "held Fin numeral proof is not a theorem"
    if let some ni := env.find? np then
      let .thmInfo _ := ni | throwError "independent Fin numeral proof is not a theorem"
      unless oi.levelParams == ni.levelParams &&
          auditRename pairs ni.type == auditRename #[] oi.type do
        throwError "literal Fin numeral proof proposition differs"
      pairs := pairs.push (np,op)
    -- If the elaborator reused the existing proof constant, no rename is
    -- necessary: the Z-body comparison below still has to be exact.
    for (newName, oldName) in pairs.extract 0 auditAliases.size do
      let a ← getConstInfo newName
      let b ← getConstInfo oldName
      let some av := a.value? | throwError "not an independent literal alias: {newName}"
      let some bv := b.value? | throwError "not a held original alias: {oldName}"
      unless a.levelParams == b.levelParams &&
          auditRename pairs a.type == auditRename #[] b.type &&
          auditRename pairs av == auditRename #[] bv do
        throwError "not the identical actual definition/type: {newName}"
    unless lit.levelParams == held.levelParams do
      throwError "original universe telescope differs"
    let some expected := auditForalls 10 litValue | throwError "not the original 10-binder literal telescope"
    let actualExpected := auditRename pairs expected
    let exactHeld := auditRename #[] held.type
    if let some mismatch ← auditProofCongr pairs 256 "fullLiteral" actualExpected exactHeld then
      throwError m!"Independent full original proposition mismatch: {mismatch}"
    Lean.addDecl (.thmDecl {
      name := `EPIPaperISexticProj.E0AlgebraicSpecialization.literal_original_Coble_actual_W_canonical_ambient_signed_generator_value,
      levelParams := held.levelParams,
      type := actualExpected,
      value := mkConst ``original_Coble_actual_W_canonical_ambient_signed_generator_value (held.levelParams.map Level.param)
    })

end EPIPaperISexticProj.E0AlgebraicSpecialization
