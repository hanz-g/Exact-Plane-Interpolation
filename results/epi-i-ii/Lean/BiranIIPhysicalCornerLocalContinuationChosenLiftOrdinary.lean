import BiranIIPhysicalCornerLocalContinuationChosenLift
import BiranIIOriginalPhysicalFamilyOwnChartFields
import BiranIINativePhysicalSelectedDirectionFields
import BiranIIOriginalFirstPhysicalSelectedVerticalLiftUnique
import BiranIIOriginalSecondSelectedCentralFixedOuterOrdinaryDerivedCorner
import Lean.Elab.Command
import Lean.Meta.AppBuilder

/-! Actual chosen physical D continuation, with ordinary inner restrictions
on the same original physical residue. Reuse the exact already checked D
proof and its actual graph/cut/rank fields. Transport the strengthened
central corner's full native payload to the prescribed original vE using
the actual original closed-cut lift uniqueness theorem, before reading
the ordinary fixed eT roster. No extra physical choice or rank computation. -/
namespace BiranII.PhysicalCornerLocalContinuationChosenLiftOrdinary
open Lean Lean.Meta Lean.Elab Command
open BiranII.PhysicalCornerLocalContinuationSchema
open BiranII.PhysicalCornerLocalContinuationChosenLiftSchema
set_option autoImplicit false

private def ringArg (xs : Array Expr) : MetaM Expr := do
  inferType (← physicalLocalLookup xs `t)

private def ringHomArg (xs : Array Expr) : MetaM Expr := do
  mkAppM ``CommRingCat.Hom.hom #[← physicalLocalLookup xs `r]

private def nativeVArg (xs : Array Expr) : MetaM Expr := do
  let ht ← inferType (← physicalLocalLookup xs `hFin)
  unless ht.getAppFn.isConstOf ``Module.Finite do
    throwError "Expected actual old global native finite module"
  pure ht.getAppArgs[1]!

private def remapOuter (mode : Nat) (xs : Array Expr) (n : Name) : MetaM Expr := do
  if mode == 1 then
    match n.eraseMacroScopes with
    | `V => nativeVArg xs
    | `J => physicalLocalLookup xs `Marks
    | `F => physicalLocalLookup xs `FOwn
    | `n => physicalLocalLookup xs `hWeight
    | `d => physicalLocalLookup xs `nV
    | `r => physicalLocalLookup xs `rFixed
    | `hInj => physicalLocalLookup xs `_hInj
    | `hCount => physicalLocalLookup xs `_hCount
    | `hCodim => physicalLocalLookup xs `_hCodim
    | `hNums => physicalLocalLookup xs `_hNums
    | `hBest => physicalLocalLookup xs `_hBest
    | m => physicalLocalLookup xs m
  else
    match n.eraseMacroScopes with
    | `R => ringArg xs
    | `r => ringHomArg xs
    | `hPoint => physicalLocalLookup xs `hPointE
    | `coords0 => physicalLocalLookup xs `coord
    | `hKer0 => physicalLocalLookup xs `hKer
    | `hEtale0 => physicalLocalLookup xs `hCoord
    | m => physicalLocalLookup xs m

private def liftedLevels (ci : ConstantInfo) (mode : Nat) (xs : Array Expr) : MetaM (List Level) := do
  if mode == 1 then
    ci.levelParams.mapM fun n => do
      match n with
      | `u => pure (Level.param `u)
      | `v => pure (Level.param `w)
      | `w => pure (Level.param `w')
      | `z => getDecLevel (← nativeVArg xs)
      | _ => throwError "Unexpected universe in checked directional field theorem"
  else
    pure (ci.levelParams.map Level.param)

private def outerApp (nm : Name) (mode : Nat) (xs : Array Expr) : MetaM Expr := do
  let ci ← getConstInfo nm
  let levels ← liftedLevels ci mode xs
  let const := mkConst nm levels
  let raw ← inferType const
  let mut ty := raw
  let mut args : Array Expr := #[]
  while ty.consumeMData.isForall do
    let .forallE n dom body bi := ty.consumeMData
      | throwError "Expected outer actual forall"
    let arg ← if bi == .instImplicit then synthInstance dom else remapOuter mode xs n
    args := args.push arg
    ty := body.instantiate1 arg
  pure (mkAppN const args)

/-- Read only actual conjunction proof projections, after the small
checked field theorem has had its exact parameters supplied. -/
private def physicalAndParts (p : Expr) : MetaM (Expr × Expr) := do
  let ty ← whnf (← inferType p)
  unless ty.getAppFn.isConstOf ``And do
    throwError "Expected checked actual field conjunction"
  let a := ty.getAppArgs[0]!
  let b := ty.getAppArgs[1]!
  pure (mkAppN (mkConst ``And.left) #[a,b,p],mkAppN (mkConst ``And.right) #[a,b,p])


universe z
private theorem payloadOnGiven {T : Sort z} (given : T) (P Q : T → Prop)
    (h : ∃ x, P x ∧ Q x) (hUnique : ∀ x, P x → x = given) : Q given := by
  obtain ⟨x,hP,hQ⟩ := h
  exact (hUnique x hP) ▸ hQ

/-- Read the actual ordinary fixed-layer roster only after transport of the full
literal selected payload. It is independent of all the intervening component
witnesses and only uses the fixed original central scheme, labels and maps.
Every discarded witness is eliminated by the exact native Exists/And recursor. -/
private partial def actualRosterProjection (ty p : Expr) (rosterName : Name) :
    MetaM (Expr × Expr) := do
  match ty.consumeMData with
  | .letE n dom val body nd =>
      withLetDecl n dom val (fun x => do
        let (r,q) ← actualRosterProjection (body.instantiate1 x) p rosterName
        unless !r.containsFVar x.fvarId! do
          throwError "Ordinary layer roster unexpectedly depends on later native local alias {n}"
        let q ← mkLetFVars (usedLetOnly := false) (generalizeNondepLet := false) #[x] q
        return (r,q)) (nondep := nd)
  | t =>
    if t.getAppFn.isConstOf rosterName then
      return (t,p)
    if t.isAppOfArity ``And 2 then
      let a := t.getAppArgs
      let q := mkAppN (mkConst ``And.right) #[a[0]!,a[1]!,p]
      return ← actualRosterProjection a[1]! q rosterName
    if t.isAppOfArity ``Exists 2 then
      let a := t.getAppArgs
      let .lam n dom body bi := a[1]!.consumeMData
        | throwError "Expected actual original selected component existential predicate"
      return ← withLocalDecl n bi dom fun x =>
        withLocalDeclD `hNative (body.instantiate1 x) fun hp => do
          let (r,q) ← actualRosterProjection (body.instantiate1 x) hp rosterName
          unless !r.containsFVar x.fvarId! && !r.containsFVar hp.fvarId! do
            throwError "Actual ordinary roster depends on discarded selected witness"
          let k ← mkLambdaFVars #[x,hp] q
          let pf := mkAppN (mkConst ``Exists.elim t.getAppFn.constLevels!)
            #[a[0]!,a[1]!,r,p,k]
          return (r,pf)
    throwError "Unexpected original selected residual head before actual ordinary fixed-layer roster: {t.getAppFn.constName?}"

/-- Exact same physical given lift and native selected residue. The original
actual own-chart and prescribed-direction field providers supply every input
to the already verified strengthened central-corner theorem; no missing
premise is introduced. -/
def physicalGivenOrdinaryRoster (xs : Array Expr) (vE hvE : Expr)
    (derivedName rosterName : Name) : MetaM (Expr × Expr) := do
  let chartName := ``BiranII.OriginalPhysicalFamilyOwnChartFields.actual_original_physical_family_own_chart_fields
  let chart ← outerApp chartName 0 xs
  let chart := mkAppN chart #[← physicalLocalLookup xs `V',← physicalLocalLookup xs `hOwn,
    ← physicalLocalLookup xs `hEach]
  let (hGraph,hRegCut) ← physicalAndParts chart
  let (hReg,hCut) ← physicalAndParts hRegCut
  let numName := ``BiranII.NativePhysicalSelectedDirectionFields.actual_physical_selected_direction_fields
  let nums ← outerApp numName 1 xs
  let (_,hCountAnd) ← physicalAndParts nums
  let (_hCount,hWAnd) ← physicalAndParts hCountAnd
  let (hW,hBestAnd) ← physicalAndParts hWAnd
  let (hBest,_hNums) ← physicalAndParts hBestAnd
  let c₀ ← forallTelescopeReducing (← inferType hW) fun is result => do
    unless is.size == 1 && result.getAppFn.isConstOf ``Eq do
      throwError "Expected exact actual per-label trace codimension equality"
    let rhs := result.getAppArgs[2]!
    mkLambdaFVars is rhs

  let app ← outerApp derivedName 0 xs
  let fields := #[← physicalLocalLookup xs `V',← physicalLocalLookup xs `hOwn,
    ← physicalLocalLookup xs `hForeign,hGraph,hReg,hCut,
    ← physicalLocalLookup xs `α,← physicalLocalLookup xs `hα,← physicalLocalLookup xs `hPoint,
    ← physicalLocalLookup xs `hOpen,← physicalLocalLookup xs `hFlat,← physicalLocalLookup xs `hFin,
    ← physicalLocalLookup xs `rOld,← physicalLocalLookup xs `ePold,← physicalLocalLookup xs `eRold,
    ← physicalLocalLookup xs `eTraceOld,← physicalLocalLookup xs `hGeomOld,c₀,hW,hBest]
  unless fields.size == 20 do throwError "Expected exact original twenty actual C5b corner operands"
  let hDerived := mkAppN app fields
  let t ← whnf (← inferType hDerived)
  unless t.isAppOfArity ``Exists 2 do
    throwError "Expected actual strengthened central chosen lift existential"
  let ea := t.getAppArgs
  let .lam n dom body bi := ea[1]!.consumeMData
    | throwError "Expected original native chosen lift family predicate"
  unless n.eraseMacroScopes == `vE && body.consumeMData.isAppOfArity ``And 2 do
    throwError "Expected exact vE lift equation paired with strengthened central payload"
  let ab := body.consumeMData.getAppArgs
  let P := Expr.lam n dom ab[0]! bi
  let Q := Expr.lam n dom ab[1]! bi
  let uniq ← outerApp ``BiranII.OriginalFirstPhysicalSelectedVerticalLiftUnique.actual_original_first_physical_selected_vertical_lift_unique 0 xs
  let hUnique ← withLocalDecl n bi dom fun vOther =>
    withLocalDeclD `hvOther (mkApp P vOther).headBeta fun hvOther => do
      let hUni := mkAppN uniq #[← physicalLocalLookup xs `α,vE,vOther,hvE,hvOther]
      let (hLift,_) ← physicalAndParts hUni
      mkLambdaFVars #[vOther,hvOther] hLift
  let hPayload := mkAppN (mkConst ``payloadOnGiven t.getAppFn.constLevels!)
    #[ea[0]!,vE,P,Q,hDerived,hUnique]
  let (r,p) ← actualRosterProjection (mkApp Q vE).headBeta hPayload rosterName
  let r ← instantiateMVars r
  let p ← instantiateMVars p
  unless !r.hasMVar && !p.hasMVar do
    throwError "Actual chosen physical ordinary roster has escaped metavariables"
  return (r,p)

private def exactOriginalDProof (xs : Array Expr) (vE hvE hSel : Expr) : MetaM Expr := do
  let c ← getConstInfo ``BiranII.PhysicalCornerLocalContinuationChosenLift.actual_physical_corner_local_continuation_chosen_lift
  let mut args : Array Expr := #[]
  for x in xs do
    let d ← x.fvarId!.getDecl
    unless d.isLet true do args := args.push x
  return mkAppN (mkConst ``BiranII.PhysicalCornerLocalContinuationChosenLift.actual_physical_corner_local_continuation_chosen_lift (c.levelParams.map Level.param))
    (args ++ #[vE,hvE,hSel])

set_option maxRecDepth 4096 in
run_cmd do
  let .defnInfo d ← getConstInfo ``BiranII.PhysicalCornerLocalContinuationChosenLiftSchema.actual_physical_corner_local_continuation_chosen_lift_statement
    | throwError "Expected independently checked original actual chosen D proposition"
  -- The verified original context opener is specialized to Expr, so retain its
  -- independently formed, already closed exact type in a local reference.
  -- Do not infer the theorem type from the proof (which may drop proof-only lets).
  let exactTyRef ← IO.mkRef (none : Option Expr)
  let pf ← liftTermElabM <| withExactChosenPhysicalContinuation fun xs _ vE hvE hSel raw => do
    let hD ← exactOriginalDProof xs vE hvE hSel
    let (r,hR) ← physicalGivenOrdinaryRoster xs vE hvE ``BiranII.OriginalSecondSelectedCentralFixedOuterOrdinaryDerivedCorner.actual_original_second_selected_central_fixed_outer_ordinary_derived_corner ``BiranII.NativeFixedOrdinaryLayerRosterTransport.NativeFixedOrdinaryLayerRosterOnActualMaps
    let all := xs ++ #[vE,hvE,hSel]
    let target := mkAppN (mkConst ``And) #[raw,r]
    let p := mkAppN (mkConst ``And.intro) #[raw,r,hD,hR]
    let ty ← mkForallFVars all target (usedLetOnly := false) (generalizeNondepLet := false)
    unless !ty.hasFVar && !ty.hasLooseBVars && !ty.hasMVar do
      throwError "Exact original chosen D plus ordinary roster type not closed"
    exactTyRef.set (some ty)
    mkLambdaFVars all p (usedLetOnly := false) (generalizeNondepLet := false)
  let some ty ← exactTyRef.get
    | throwError "Original exact chosen D context did not supply the complete raw proposition"
  unless !ty.hasFVar && !ty.hasLooseBVars && !ty.hasMVar &&
    !pf.hasFVar && !pf.hasLooseBVars && !pf.hasMVar do
    throwError "Original chosen physical D plus ordinary roster theorem not closed"
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.PhysicalCornerLocalContinuationChosenLiftOrdinary.actual_physical_corner_local_continuation_chosen_lift_ordinary
    levelParams := d.levelParams, type := ty, value := pf })
end BiranII.PhysicalCornerLocalContinuationChosenLiftOrdinary
