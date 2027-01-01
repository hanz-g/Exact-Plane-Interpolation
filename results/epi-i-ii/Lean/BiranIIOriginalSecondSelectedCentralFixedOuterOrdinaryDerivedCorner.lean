import BiranIIOriginalSecondSelectedCentralFixedOuterDerivedCorner
import BiranIIOriginalSecondSelectedCentralDerivedOrdinaryOldPackedTransport
import BiranIINativeFixedOrdinaryLayerRosterTransport
import Lean.Elab.Command
import Lean.Elab.Tactic

namespace BiranII.OriginalSecondSelectedCentralFixedOuterOrdinaryDerivedCorner
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
open BiranII.OriginalGluedSelectedZeroFiberMark
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w w'

open BiranII.OriginalFirstGluedRelativeGraphSection
open BiranII.OriginalPrincipalRatioGraph
open BiranII.OriginalFirstPhysicalSecondOwnMarkSplit
open BiranII.OriginalFirstPhysicalSecondAffineRees
open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
open BiranII.OriginalAbsoluteFirstCenterOffSupportProj
open reesAlgebra
open BiranII.OriginalSecondOwnAffineReesOffCenterIso BiranII.OpenChartOffSupportSeam
open BiranII.OriginalSecondOwnAffineOffCenterCartesian
open BiranII.OriginalSecondRelativeGlueBase
open BiranII.SecondRelativeReesFixedDiagram
open BiranII.OriginalSecondRelativeReesPhysicalCharts
open BiranII.SecondRelativeReesFixedGluing
open BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalSecondRelativeReesBlowup
open BiranII.OriginalSecondCenterPhysicalParameterZeroMarks
open BiranII.OriginalSecondRelativeReesPhysicalCut
open BiranII.OriginalSecondOwnAffineParameterZeroChart
open BiranII.OriginalSecondOwnAffineReesParameterCutGraded
open BiranII.OriginalSecondOwnAffineReesParameterCutProjCartesian
open BiranII.SecondReesPhysicalCutCoverCore
open BiranII.OriginalSecondRelativeReesPhysicalCutMarkedChart
open BiranII.OriginalSecondRelativeReesPhysicalCutOffChart
open BiranII.OriginalSecondCenterPhysicalParameterZeroCover
open BiranII.OriginalFirstPrebaseStrictSurfaceImage BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalSurfaceAffineLabel
open BiranII.SecondCutSchematicUnionOpenTest BiranII.SecondCutMarkedVerticalIdealZero
open BiranII.OriginalFirstPhysicalFiniteUnionAmbientReadback
open BiranII.OriginalSecondPhysicalSchematicCentralUnion BiranII.OriginalSecondPhysicalCentralVerticalDisjoint
open BiranII.NativeFiniteSchematicUnionLineSections BiranII.NativeClosedLineDiagram
open EPI.ActualOpenDualFrame Opposite
open BiranII.OriginalSecondPhysicalSelectedSchematicCentralUnion
open BiranII.OriginalSecondSelectedCentralNativeLineSections
open BiranII.OriginalFirstWeightedVerticalGlobalAtlas BiranII.OriginalSecondHorizontalRegularAtlas
open BiranII.SecondNativeWholeLineCofinalFrames
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeFrameTransport
open scoped BigOperators
open BiranII.OriginalSecondWholeWeightedKCofinal BiranII.OriginalSecondSelectedCentralClosedIdealInputs
open BiranII.SelectedClosedLineEqualizerCore
open BiranII.OriginalSecondSelectedCentralWeightedLineSections
open BiranII.OriginalSecondSelectedCentralVerticalRestriction
open BiranII.OriginalSecondSelectedAttachingPrescribedJetDefect
open BiranII.OriginalSecondSelectedVerticalPrescribedUpperJetSections
open BiranII.NativeCanonicalBetaUpperReadback BiranII.NativeSelectedAttachingDefectComparison
open BiranII.OriginalTauFirstPlaneLabels EPIPaperI.CriticalProjectiveX0WeightFrame
attribute [local instance] MvPolynomial.gradedAlgebra
open BiranII.OriginalSecondSelectedCentralWeightedPrescribedVerticalJets
open BiranII.OriginalSecondPhysicalVerticalComponent
open BiranII.NativeCentralCornerFromSelectedVerticalJets BiranII.NativeCentralMultiSeam BiranII.NativeSelectedClosedLineLinearEqualizer
open BiranII.NativePushforwardGlobalSectionsCokernel
open AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSecondSelectedVerticalPrescribedGammaJets BiranII.NativeCanonicalGammaJetComparison
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSecondSelectedStrictWeightedLine BiranII.OriginalSecondSelectedFixedMarkedLayerMaps
open BiranII.NativeCentralFixedOuterDerivedCorner BiranII.NativeCentralFixedOuterLayerMap
open BiranII.NativeIsoGroundGlobalSections BiranII.NativeAttachingBinaryProjectiveFractions
open BiranII.OriginalFirstPlaneCoordinateWitness BiranII.ProjectiveLabelledHyperplaneMap
open BiranII.NativeTopJetTraceMotion EPI.ActualSiteTensorSection
open BiranII Module LinearMap
open BiranII.OriginalSecondSelectedFixedMarkedOrdinaryInnerLayerMaps
open BiranII.NativeFixedOrdinaryLayerRosterTransport
open Lean Lean.Meta Lean.Elab Lean.Elab.Command

private partial def exactOuterNames (e : Expr) : List Name :=
  match e.consumeMData with
  | .forallE n _ body _ => (if n.isAnonymous then Name.mkSimple "_" else n.eraseMacroScopes) :: exactOuterNames body
  | _ => []

private def exactInnerNames : List Name :=
  [`sV, `S, `X₀, `pX, `X', `V, `U, `W, `D, `qE, `hOwn, `hOther, `G, `pE, `C, `uE, `JC, `K, `jC, `g, `sZero, `F, `fBase, `fCut, `L, `B, `cV, `J2, `τV, `c, `Jv, `I₀, `axis, `hGraph, `hReg, `hCut, `Istrict, `Inv, `JV, `JH, `qV, `fY, `Dline, `Vline, `Ltrue, `N₀, `α, `hα, `hResidue, `hOpen, `hFlat, `fZ, `Zk, `a, `Isel, `Jsel, `Mcentral, `rZ, `overY, `overZ, `Ipre, `upre, `Mpre, `Ei, `Eabs, `ground, `Rold, `baseOld, `PP, `PPlane, `jL, `overOld, `finiteMarks, `fintypeMarks, `FOwn, `coords, `hWeight, `hFin, `rOld, `ePold, `eRold, `eTraceOld, `hGeomOld, `c₀, `finOld, `rFixed, `Wsel, `hcW, `hBest, `Vbase, `eV, `JG, `bV]

private partial def rawPrefixSize (e : Expr) : Nat :=
  match e.consumeMData with
  | .forallE _ _ b _ => rawPrefixSize b + 1
  | .letE _ _ _ b _ => rawPrefixSize b + 1
  | _ => 0

private partial def rawPrefixLetNames (e : Expr) : Array Name :=
  match e.consumeMData with
  | .forallE _ _ b _ => rawPrefixLetNames b
  | .letE n _ _ b _ => #[n] ++ rawPrefixLetNames b
  | _ => #[]

private def exactCornerNames (e : Expr) : MetaM (List Name) := do
  let os := exactOuterNames e
  unless os.getLast? == some `hD₀ do
    throwError "Expected exact original outer derived-corner native telescope"
  let names := os ++ exactInnerNames
  unless names.length == rawPrefixSize e do
    throwError "Unexpected exact original derived-corner raw binder count {rawPrefixSize e} vs {names.length}"
  return names

private def rawCornerLocal (xs : Array Expr) (n : Name) : MetaM Expr := do
  for x in xs.reverse do
    let d ← x.fvarId!.getDecl
    if d.userName.eraseMacroScopes == n then return x
  throwError "Missing exact original derived-corner operand {n}"

private def rawCornerClass (xs : Array Expr) (n : Name) : MetaM Expr := do
  for x in xs do
    let t ← inferType x
    if t.consumeMData.getAppFn.isConstOf n then return x
  throwError "Missing actual original derived-corner instance {n}"

private def rosterResult (xs : Array Expr) (res : Name) : MetaM Expr := do
  let Ipre ← rawCornerLocal xs `Ipre
  let t ← inferType Ipre
  unless t.consumeMData.getAppFn.isConstOf ``AlgebraicGeometry.Scheme.IdealSheafData do
    throwError "Expected literal original old strict ideal type"
  let X₀ := t.consumeMData.getAppArgs.back!
  let c ← getConstInfo res
  let us := c.levelParams.map fun n => Level.param (if n == `v then `w' else n)
  return mkAppN (mkConst res us) #[
    ← rawCornerLocal xs `k, ← rawCornerClass xs ``Field, ← rawCornerClass xs ``Infinite,
    ← rawCornerLocal xs `Zk, X₀, ← rawCornerLocal xs `overZ, ← rawCornerLocal xs `ι,
    ← rawCornerLocal xs `Isel, ← rawCornerLocal xs `Jsel, ← rawCornerLocal xs `Mcentral,
    Ipre, ← rawCornerLocal xs `overOld, ← rawCornerLocal xs `Mpre,
    ← rawCornerLocal xs `nV, ← rawCornerLocal xs `rFixed, ← rawCornerLocal xs `Wsel,
    ← rawCornerLocal xs `Marks, ← rawCornerLocal xs `FOwn, ← rawCornerLocal xs `coords,
    ← rawCornerLocal xs `hWeight]

-- Only the final right-spine bestCorner in the actual original conclusion
-- is extended; all old local cohomology equations and exact lift binders remain.
private partial def appendCornerRoster (e extra : Expr) : MetaM Expr := do
  match e.consumeMData with
  | .letE n ty val body nd =>
    return .letE n ty val (← appendCornerRoster body extra) nd
  | t =>
    if t.isAppOfArity ``Exists 2 then
      let a := t.getAppArgs
      let .lam n dom b bi := a[1]!.consumeMData
        | throwError "Expected exact original chosen-fibre existential lambda"
      return mkAppN t.getAppFn #[a[0]!, .lam n dom (← appendCornerRoster b extra) bi]
    if t.isAppOfArity ``And 2 then
      let a := t.getAppArgs
      return mkAppN t.getAppFn #[a[0]!, ← appendCornerRoster a[1]! extra]
    unless t.getAppFn.isConstOf ``BiranII.bestCorner do
      throwError "Expected literal original terminal bestCorner unchanged"
    return mkAppN (mkConst ``And) #[t,extra]

private partial def withExactCornerType (ty : Expr) (names : List Name) (keep : Array Expr)
    (res : Name) : MetaM Expr := do
  match ty.consumeMData, names with
  | .forallE _ dom b bi, n :: ns =>
      withLocalDecl n bi dom fun x =>
        withExactCornerType (b.instantiate1 x) ns (keep.push x) res
  | .letE _ dom val b nd, n :: ns =>
      withLetDecl n dom val (fun x =>
        withExactCornerType (b.instantiate1 x) ns (keep.push x) res) (nondep := nd)
  | t, [] =>
      unless t.isAppOfArity ``Exists 2 do
        throwError "Expected actual original chosen lift family"
      let extra ← rosterResult keep res
      let out ← appendCornerRoster t extra
      -- Keep EVERY raw original let, including ones used only by the proof.
      -- The default usedLetOnly=true deleted two original let operands.
      let preserved ← mkForallFVars keep out (usedLetOnly := false) (generalizeNondepLet := false)
      let compact ← mkForallFVars keep out (usedLetOnly := true) (generalizeNondepLet := false)
      let compactNames := rawPrefixLetNames compact
      let omitted := (rawPrefixLetNames preserved).filter fun n => !(compactNames.contains n)
      unless rawPrefixSize preserved == keep.size &&
          rawPrefixSize compact + 2 == rawPrefixSize preserved && omitted.size == 2 do
        throwError "Unexpected raw original let preservation: all {rawPrefixSize preserved}, compact {rawPrefixSize compact}, omitted {omitted}"
      return preserved
  | _, _ => throwError "Unexpected original derived-corner raw binders"

open Lean.Elab.Tactic
elab "intro_exact_corner_scope" : tactic => do
  let g ← getMainGoal
  let ty ← g.getType
  let names ← exactCornerNames ty
  let (_,g') ← g.introN names.length names
  replaceMainGoal [g']

set_option maxRecDepth 4096 in
run_cmd do
  let h ← getConstInfo ``BiranII.OriginalSecondSelectedCentralFixedOuterDerivedCorner.actual_original_second_selected_central_fixed_outer_derived_corner
  let ty ← liftTermElabM do
    let names ← exactCornerNames h.type
    withExactCornerType h.type names #[] ``BiranII.NativeFixedOrdinaryLayerRosterTransport.NativeFixedOrdinaryLayerRosterOnActualMaps
  let stx ← match Parser.runParserCategory (← getEnv) `term "by\n  intro_exact_corner_scope\n  classical\n  let _ : Y.Over (Spec (CommRingCat.of k)) := overY\n  let _ : Zk.Over (Spec (CommRingCat.of k)) := overZ\n  let _ : Ipre.subscheme.Over (Spec (CommRingCat.of k)) := overOld\n  let _ : ∀ i, Finite (Marks i) := finiteMarks\n  let _ : ∀ i, Fintype (Marks i) := fintypeMarks\n  let _ : Module.Finite k Γ(Mpre,⊤) := finOld\n  obtain ⟨hFrame,hEq,hLoc⟩ :=\n    BiranII.OriginalSecondSelectedCentralDerivedLocalData.actual_original_second_selected_central_derived_local_data\n      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)\n      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E hEtBase hPoint hProper hGood\n      coords0 hKer0 hEtale0 sH nH dir hr hAxes nV D₀ hD₀ V hOwn hOther hGraph hReg hCut α hα hResidue hOpen hFlat\n  obtain ⟨vE,hvE,hLoc'⟩ := hLoc\n  refine ⟨vE,hvE,?_⟩\n  intro fE Bsel gB rB IB Mlocal Esel eSel Hsel\n  obtain ⟨bSel,lE,eP,hGeom,hTail⟩ := hLoc'\n  refine ⟨bSel,lE,eP,hGeom,?_⟩\n  intro w β\n  obtain ⟨hSq,hUpper,hDefect,hGamma⟩ := hTail\n  refine ⟨hGamma,?_⟩\n  intro γ cTrue\n  obtain ⟨eX,_hX,hXGround,eM,hPacked⟩ :=\n    BiranII.OriginalSecondSelectedCentralDerivedOrdinaryOldPackedTransport.actual_original_second_selected_central_derived_ordinary_old_packed_transport\n      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)\n      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E hEtBase hPoint hProper hGood\n      coords0 hKer0 hEtale0 sH nH dir hr hAxes nV D₀ hD₀ V hOwn hOther hGraph hReg hCut α hα hResidue hOpen hFlat\n      rOld ePold eRold eTraceOld hGeomOld hFrame vE hvE\n  let _ : Isel.subscheme.Over (Spec (CommRingCat.of k)) := ⟨Isel.subschemeι ≫ rZ⟩\n  let _ : Isel.subschemeι.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩\n  let _ : eX.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hXGround⟩\n  let _ : ∀ i, (Rold i).subscheme.Over (Spec (CommRingCat.of k)) := fun i => ⟨baseOld i⟩\n  let _ : ∀ i, (rOld i).IsOver (Spec (CommRingCat.of k)) := fun i => ⟨by\n    change rOld i ≫ upre ≫ π = baseOld i\n    rw [← Category.assoc,(hGeomOld i).2.1,Category.assoc,hbase,Category.comp_id]⟩\n  let eOldData (i : ι) : NativeFixedOldAttachingTwistData (k' := k)\n      (X₁ := (Rold i).subscheme) (X₂ := Ipre.subscheme) (rOld i) Mpre (nV i) :=\n    ⟨eRold i,eTraceOld i⟩\n  have hOldGround (i : ι) : (eOldData i).Grounded (baseOld i) := (hGeomOld i).2.2.2.2.2\n  have hLayer (i : ι) : NativeFixedMarkedOrdinaryLayerConclusion k (X := Zk) (R₀ := (Rold i).subscheme)\n      Isel Jsel Mcentral Ipre eX Mpre eM i (rOld i) (nV i) (eOldData i) (hOldGround i)\n      (FOwn i) (coords i) (hWeight i) := hPacked i\n  obtain ⟨eSource,eT,hOuter,hRange,hOrdinary⟩ :=\n    BiranII.NativeFixedOrdinaryLayerRosterTransport.actual_native_fixed_ordinary_layer_roster_transport\n      k Isel Jsel Mcentral Ipre eX Mpre eM (fun i => (Rold i).subscheme) rOld nV eOldData hOldGround\n      FOwn coords hWeight hLayer\n  have hCorner := actual_native_central_fixed_outer_derived_corner k rZ Isel Jsel Mcentral hEq\n    Bsel Esel rB bSel w Hsel IB Mlocal FOwn coords hWeight nV\n    (fun i => (eSel i ≫ lE i) ≫ Eabs i = (eSel i ≫ eV i) ≫ c)\n    hSq hUpper hDefect hGamma rFixed Wsel c₀ hcW hBest eSource eT hOuter hRange\n  exact ⟨hCorner.1,hCorner.2,⟨eSource,eT,hOuter,hRange,hOrdinary⟩⟩" with
    | .ok s => pure s
    | .error e => throwError e
  let pf ← liftTermElabM do
    let v ← Term.elabTermEnsuringType stx (some ty) (implicitLambda := false)
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars v
  unless !ty.hasFVar && !ty.hasLooseBVars && !ty.hasMVar &&
    !pf.hasFVar && !pf.hasLooseBVars && !pf.hasMVar do
    throwError "Original actual central ordinary-derived-corner theorem not closed"
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalSecondSelectedCentralFixedOuterOrdinaryDerivedCorner.actual_original_second_selected_central_fixed_outer_ordinary_derived_corner
    levelParams := h.levelParams, type := ty, value := pf })
end
end BiranII.OriginalSecondSelectedCentralFixedOuterOrdinaryDerivedCorner
