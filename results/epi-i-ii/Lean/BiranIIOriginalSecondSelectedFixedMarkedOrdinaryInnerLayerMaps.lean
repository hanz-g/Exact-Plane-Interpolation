import BiranIINativeSelectedOrdinaryMarkWitness
import BiranIINativeOrdinaryInnerFixedLayerComparison
import BiranIIOriginalSecondSelectedFixedMarkedLayerMaps
import BiranIIOriginalSecondSelectedVerticalPrescribedGammaJets
import BiranIIOriginalSecondSelectedCentralVerticalCohomology
import BiranIIOriginalSecondSelectedCentralVerticalGammaHOneDefect
import Lean.Elab.Command
import Lean.Elab.Tactic

namespace BiranII.OriginalSecondSelectedFixedMarkedOrdinaryInnerLayerMaps
open BiranII.NativeWeightedLineDirectImage BiranII.OriginalSecondSelectedVerticalWeightedDirectImage
open BiranII.NativeSelectedLineProjectionFactors BiranII.OriginalSecondSelectedVerticalCover
open EPI.ActualSiteTensorSection
open BiranII.NativeIdealDirectImage
open EPI.ActualNativeRegularIdealPullback
open BiranII.RegularPrincipalIdealOpenCover BiranII.WeightedHorizontalComplement
open BiranII.SecondReesPhysicalCutCoverCore BiranII.SecondGraphIdealRegularAtlas
open BiranII.OriginalFirstNativeExceptionalIdealSheaf
open BiranII.OriginalSecondOwnAffineReesParameterCutProjCartesian
open scoped BigOperators
open BiranII.OriginalSecondPhysicalVerticalMarkedRees BiranII.OriginalSecondPhysicalVerticalOffRees
open BiranII.SecondPhysicalVerticalMarkedRange BiranII.OriginalFirstPhysicalSelectedVerticalCover
open BiranII.SecondReesPhysicalCutChartData
open BiranII.OriginalSecondRelativeReesPhysicalCutMarkedChart BiranII.OriginalSecondPhysicalVerticalComponent
open BiranII.OriginalFirstPhysicalSelectedVerticalCutIso BiranII.SecondPhysicalVerticalMarkedReesCore
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalSecondCenterPhysicalZeroSameChartIdeal
open AlgebraicGeometry.Scheme.IdealSheafData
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
open BiranII.OriginalFirstCenterRelativeGlued BiranII.OriginalAbsoluteFirstCenterCover
open BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalSecondRelativeReesBlowup
open BiranII.OriginalSecondCenterPhysicalParameterZeroMarks
open BiranII.OriginalSecondRelativeReesPhysicalCut
open BiranII.OriginalSecondOwnAffineParameterZeroChart
open BiranII.OriginalSecondOwnAffineReesParameterCutGraded
open BiranII.OriginalSecondOwnAffineReesParameterCutProjCartesian
open BiranII.OriginalSecondRelativeReesPhysicalCutMarkedComparison
open BiranII.OriginalFirstPrebaseWeightedVerticalFramedOpen
open BiranII.OriginalSecondPhysicalVerticalHorizontalRegularAtlas
open BiranII.OriginalSecondHorizontalRegularAtlas
open BiranII.VerticalWholeLineRegularHorizontal
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
attribute [local instance] MvPolynomial.gradedAlgebra
open BiranII.OriginalSecondSelectedVerticalCover
open BiranII.NativeSelectedLineProjectionFactors BiranII.NativeSelectedThreeFactorFrames
open BiranII.NativePullbackTrivialOnFrame
open scoped TensorProduct
open BiranII.NativeSelectedGroundProjection
open BiranII.OriginalSecondSelectedVerticalCanonicalWeightedLineGrounded
open BiranII.OriginalSecondSelectedVerticalWeightedEvaluation
open BiranII.NativeSelectedGroundProjection
open BiranII.NativeSelectedWeightedDegreeHZero BiranII.NativeWeightedLineKernel
open BiranII.OriginalSecondSelectedVerticalWeightedBeta
open BiranII.OriginalSecondSelectedVerticalCanonicalMarkDirection BiranII.OriginalEntryCanonicalMarkedDirection
open BiranII.OriginalSecondSelectedVerticalLineAmbient BiranII.NativeSelectedBetaJetKernel
open BiranII.SelectedOriginalWeightedJetDefects
open BiranII.OriginalSecondSelectedVerticalCanonicalBetaJets
open BiranII.OriginalSecondSelectedAttachingRestrictionKernel
open BiranII.NativeSelectedTwoWitnessAlignment BiranII.NativeAttachingRestrictionJetRank
open BiranII.NativeSelectedAttachingRestrictionKernel
open BiranII.NativePushforwardGlobalSectionsCokernel BiranII.NativeClosedLineDiagram
open BiranII.OriginalFirstPlaneCoordinateWitness
open BiranII.OriginalTauFirstPlaneLabels BiranII EPIOneMarkedRees EPI.PolynomialJet
open EPIPaperI.CriticalProjectiveX0WeightFrame EPILinearEquivCokernelOfSquare
open BiranII.NativeSelectedAttachingDefectComparison
open BiranII.NativeRationalPointFrameChoice BiranII.OriginalEntryPrescribedDirectionReadback
open BiranII.OriginalSecondSelectedAttachingJetDefect
open BiranII.OriginalSecondSelectedAttachingPrescribedJetDefect
open BiranII.OriginalSecondSelectedAttachingMapGeometry
open BiranII.NativeSelectedAttachingTopLayerTrace BiranII.NativeAttachingTopLayerComparison
open BiranII.NativeIdealDirectImage BiranII.ProjectiveLabelledHyperplaneMap
open BiranII.OriginalSecondSelectedAttachingPrescribedTopLayer
open BiranII.OriginalSecondSelectedCentralVerticalRestriction BiranII.NativeSelectedComponentLineSections
open BiranII.NativeCentralFixedMarkedLayerMaps BiranII.NativeCentralFixedSeamGeometry
open BiranII.NativeCentralFixedOuterLayerMap BiranII.NativeCentralMultiSeam
open BiranII.NativeSelectedClosedLineLinearEqualizer
open BiranII.NativeClosedLineDiagram BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeIsoGroundGlobalSections BiranII.NativeAttachingTopLayerComparison
open BiranII.NativeTopJetTraceMotion BiranII.NativeAttachingBinaryProjectiveFractions
open BiranII.OriginalSecondRelativeReesPhysicalCut
open BiranII Module LinearMap
open BiranII.OriginalSecondSelectedFixedMarkedLayerMaps
open BiranII.OriginalSecondSelectedVerticalPrescribedGammaJets
open BiranII.OriginalSecondSelectedCentralVerticalCohomology
open BiranII.NativeSelectedComponentGammaHOneDefect
open BiranII.NativeSelectedOrdinaryMarkWitness BiranII.NativeOrdinaryInnerFixedLayerComparison
open BiranII.OriginalOrdinaryInnerPlaneMarkedRoster BiranII.OriginalOrdinaryPlaneAttachingDefects
universe w₂ w₃

def NativeFixedMarkedOrdinaryLayerConclusion
    (K : Type u) [Field K] [Infinite K]
    {X X₀ R₀ : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
    {ι₂ : Type w₂} (I₂ : X.IdealSheafData) (J₂ : ι₂ → X.IdealSheafData)
    (M₂ : X.Modules) (I₀ : X₀.IdealSheafData)
    [I₀.subscheme.Over (Spec (CommRingCat.of K))] [I₂.subscheme.Over (Spec (CommRingCat.of K))]
    [I₂.subschemeι.IsOver (Spec (CommRingCat.of K))]
    (eX₂ : I₂.subscheme ≅ I₀.subscheme) [eX₂.hom.IsOver (Spec (CommRingCat.of K))]
    (M₀₂ : I₀.subscheme.Modules)
    (eM₂ : (Scheme.Modules.pullback I₂.subschemeι).obj M₂ ≅
      (Scheme.Modules.pullback eX₂.hom).obj M₀₂)
    (i₂ : ι₂) [R₀.Over (Spec (CommRingCat.of K))]
    (r₀₂ : R₀ ⟶ I₀.subscheme) [r₀₂.IsOver (Spec (CommRingCat.of K))]
    (d₂ : ℕ) (e₀₂ : NativeFixedOldAttachingTwistData (k' := K) r₀₂ M₀₂ d₂)
    (hW₂ : e₀₂.Grounded (R₀ ↘ Spec (CommRingCat.of K)))
    {μ₂ : Type w₃} (s₂ : Finset μ₂) (p₂ : μ₂ → K × K) (n₂ : μ₂ → ℕ) : Prop :=
    let Eiso₂ := (nativeActualIsoPullbackGroundSections K eX₂ M₀₂).trans
      (nativeActualModuleIsoGroundSections K eM₂.symm)
    let eSource₂ := Eiso₂.trans (nativeActualPushforwardGlobalSectionsEquiv K I₂.subschemeι
      ((Scheme.Modules.pullback I₂.subschemeι).obj M₂)).symm
    let rFixed₂ : Γ(M₀₂,⊤) →ₗ[K] Layer K d₂ :=
      nativeFixedOldAttachingLayerMap K r₀₂ M₀₂ d₂ e₀₂.plane hW₂ e₀₂.iso
    ∃ eT₂ : nativeClosedGlobalLine (I₂ ⊔ J₂ i₂) M₂ ≃ₗ[K] Layer K d₂,
      (∀ x : Γ(M₀₂,⊤),
        eT₂ (nativeCentralStrictMap K I₂ J₂ M₂ i₂ (eSource₂ x)) = rFixed₂ x) ∧
      (LinearMap.range (nativeCentralVerticalMap K I₂ J₂ M₂ i₂)).map eT₂.toLinearMap =
        LinearMap.range (topJetTrace (fun a : s₂ => n₂ a.val) (fun a : s₂ => p₂ a.val) d₂) ∧
      OrdinaryInnerPlaneMarkedWitness K (fun a : s₂ => p₂ a.val) (fun a : s₂ => n₂ a.val) d₂ ∧
      (∀ {O Eord : Scheme.{u}}
        (rO : O ⟶ Spec (CommRingCat.of K)) (bOrd : O ⟶ Eord)
        (wOrd : Eord ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) K))
        (Dord : O.IdealSheafData) (Lord Lminus : O.Modules),
        OrdinaryCanonicalAttachingDefects K rO bOrd wOrd Dord Lord Lminus
          (Finset.univ : Finset s₂) (fun a : s₂ => p₂ a.val) (fun a : s₂ => n₂ a.val) d₂ →
        OrdinaryInnerFixedLayerComparison K I₂ (J₂ i₂) M₂ rO Dord Lord Lminus s₂ p₂ n₂ d₂ eT₂)

open Lean Lean.Meta Lean.Elab Lean.Elab.Command
private partial def exactFixedTail (e : Expr) (srcName dstName : Name) : MetaM Expr := do
  match e.consumeMData with
  | .forallE n ty body bi =>
    return .forallE n ty (← exactFixedTail body srcName dstName) bi
  | .letE n ty val body nd =>
    return .letE n ty val (← exactFixedTail body srcName dstName) nd
  | t =>
    unless t.getAppFn.isConstOf srcName do
      throwError "Expected exact original fixed-marked result head"
    let .const _ us := t.getAppFn | throwError "Expected actual original fixed-marked constant"
    return mkAppN (mkConst dstName us) t.getAppArgs

open Lean.Elab.Tactic

private partial def exactOuterNames (e : Expr) : List Name :=
  match e.consumeMData with
  | .forallE n _ body _ => (if n.isAnonymous then Name.mkSimple "_" else n.eraseMacroScopes) :: exactOuterNames body
  | _ => []

private partial def exactBinderKinds (e : Expr) : Array Bool :=
  match e.consumeMData with
  | .forallE _ _ body _ => #[true] ++ exactBinderKinds body
  | .letE _ _ _ body _ => #[false] ++ exactBinderKinds body
  | _ => #[]

elab "intro_original_fixed_scope" : tactic => do
  let goal ← getMainGoal
  let ty ← goal.getType
  let outer := exactOuterNames ty
  unless outer.getLast? == some `hAxes do
    throwError "Expected exact original outer fixed-marked telescope ending at hAxes"
  let inner : List Name := [`finiteMarks, `fintypeMarks, `FOwn, `S, `X₀, `pX, `X', `V, `U, `W, `D, `qE, `hOwn, `hOther, `G, `pE, `C, `uE, `JC, `K, `jC, `sZero, `F, `fCut, `fBase, `z₀, `y, `c, `Jv, `Vbase, `eV, `JG, `bV, `B, `cV, `J2, `Jbase, `JH, `axis, `hReg, `hCut, `hGraph, `Z, `m₀, `Ei, `Eabs, `ground, `Jw, `g, `fY, `Dline, `Vline, `Ltrue, `PP, `PPlane, `α, `hOpen, `hFlat, `vE, `hvE, `fE, `Esel, `Bsel, `eSel, `gB, `Hsel, `Ksel, `Lsel, `gK, `rS, `rB, `hα, `hPoint, `Ua, `Ipre, `I_B, `L, `fZ, `Zk, `a, `rZ, `Jsel, `Isel, `Mcentral, `upre, `Mpre, `Rold, `baseOld, `jL, `coords, `hFrame, `eX, `hX, `hXGround, `eM, `rOld, `hOld, `hOldY, `ePold, `hCanonOld, `eOld, `hOldCan, `hOldGround, `overZ, `overI, `overOld, `overR, `overIi, `overX, `overOldR]
  let names := outer ++ inner
  let kinds := exactBinderKinds ty
  unless names.length == kinds.size do
    throwError "Unexpected original fixed-marked raw binder count {kinds.size} vs named {names.length}"
  let (fs,g) ← goal.introN kinds.size names
  g.withContext do
    let h ← getConstInfo ``BiranII.OriginalSecondSelectedFixedMarkedLayerMaps.actual_original_selected_fixed_marked_layer_maps
    let args := (fs.zip kinds).filterMap fun (f,isForall) => if isForall then some (mkFVar f) else none
    let newTail ← g.getType
    let hTy ← exactFixedTail newTail ``BiranII.OriginalSecondSelectedFixedMarkedOrdinaryInnerLayerMaps.NativeFixedMarkedOrdinaryLayerConclusion ``BiranII.OriginalSecondSelectedFixedMarkedLayerMaps.NativeFixedMarkedLayerConclusion
    let p := mkAppN (mkConst ``BiranII.OriginalSecondSelectedFixedMarkedLayerMaps.actual_original_selected_fixed_marked_layer_maps (h.levelParams.map Level.param)) args
    let (_,g') ← g.note `hFixed p (some hTy)
    replaceMainGoal [g']

set_option maxRecDepth 4096 in
run_cmd do
  let h ← getConstInfo ``BiranII.OriginalSecondSelectedFixedMarkedLayerMaps.actual_original_selected_fixed_marked_layer_maps
  let ty ← liftTermElabM <| exactFixedTail h.type ``BiranII.OriginalSecondSelectedFixedMarkedLayerMaps.NativeFixedMarkedLayerConclusion ``BiranII.OriginalSecondSelectedFixedMarkedOrdinaryInnerLayerMaps.NativeFixedMarkedOrdinaryLayerConclusion
  let stx ← match Parser.runParserCategory (← getEnv) `term "by\n  intro_original_fixed_scope\n  classical\n  let _ : Finite (Marks i) := finiteMarks\n  let _ : Fintype (Marks i) := fintypeMarks\n  let _ : Zk.Over (Spec (CommRingCat.of k)) := overZ\n  let _ : Isel.subscheme.Over (Spec (CommRingCat.of k)) := overI\n  let _ : Ipre.subscheme.Over (Spec (CommRingCat.of k)) := overOld\n  let _ : Rold.subscheme.Over (Spec (CommRingCat.of k)) := overR\n  let _ : Isel.subschemeι.IsOver (Spec (CommRingCat.of k)) := overIi\n  let _ : eX.hom.IsOver (Spec (CommRingCat.of k)) := overX\n  let _ : rOld.IsOver (Spec (CommRingCat.of k)) := overOldR\n  unfold NativeFixedMarkedLayerConclusion at hFixed\n  obtain ⟨eFixed,hOuter,hW⟩ := hFixed\n  obtain ⟨bSel,lE,eP,_mZero,_mOwn,mSel,_hPB,_hCanon,_hProj,_hRead,hIso,_hGround,\n    _hZero,_hOwnMark,hSel,_hK,hDisj,hTopTail⟩ :=\n    actual_original_selected_attaching_prescribed_top_layer\n      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)\n      (hI := hI) (avoid := avoid) (owns := owns) hProperFirst t r M h0 E i hEtBase hs hGood s weight dir\n      D₀ hD₀ sV weightV hi coord hKer hEtale hr hAxes\n      V hOwn hOther hReg hCut hGraph α hOpen hFlat vE hvE hα hPoint\n  obtain ⟨hm,_hDefect,hTop⟩ := hTopTail\n  let wPlane := (eSel ≫ lE) ≫ eP.hom\n  let _ : IsIso wPlane := hIso\n  have hGammaLocal := actual_original_selected_vertical_prescribed_gamma_jets\n      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)\n      (hI := hI) (avoid := avoid) (owns := owns) hProperFirst t r M h0 E i hEtBase hs hGood s weight dir\n    D₀ hD₀ sV weightV hi coord hKer hEtale hr hAxes\n    V hOwn hOther hReg hCut hGraph α hOpen hFlat vE hvE hα hPoint\n  obtain ⟨_eB,_eR,_hAmb,_hBG,_hIB,_hR,_hTri,hSq,hCohom⟩ :=\n    actual_original_second_selected_central_vertical_cohomology\n      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)\n      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E i V hOwn hOther α vE hvE Ltrue hFrame\n  have hGamma := actual_native_selected_component_gamma_HOne_finite_defect k rB\n    ((Jsel i).subschemeι ≫ rZ) Lsel ((Scheme.Modules.pullback (Jsel i).subschemeι).obj Mcentral)\n    FOwn coords (fun a => weight ⟨i,a⟩) (weightV i) hGammaLocal hCohom\n  have hOrdinary : OrdinaryInnerPlaneMarkedWitness k\n      (fun a : FOwn => coords a.val) (fun a : FOwn => weight ⟨i,a.val⟩) (weightV i) :=\n    actual_native_selected_ordinary_mark_witness k wPlane coords mSel\n      (fun a => (hSel a).2.2.1) hDisj hm FOwn (fun a => weight ⟨i,a⟩) (weightV i)\n  unfold NativeFixedMarkedOrdinaryLayerConclusion\n  refine ⟨eFixed,hOuter,hW,hOrdinary,?_⟩\n  intro O Eord rO bOrd wOrd Dord Lord Lminus hOrd\n  exact actual_native_ordinary_inner_fixed_layer_comparison k Isel (Jsel i) Mcentral\n    rB bSel wPlane I_B Lsel rO bOrd wOrd Dord Lord Lminus FOwn coords\n    (fun a => weight ⟨i,a⟩) (weightV i) eFixed hW hSq hTop hGamma hOrd\n" with
    | .ok s => pure s
    | .error e => throwError e
  let pf ← liftTermElabM do
    let p ← Term.elabTermEnsuringType stx (some ty) (implicitLambda := false)
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars p
  unless !ty.hasFVar && !ty.hasLooseBVars && !ty.hasMVar &&
    !pf.hasFVar && !pf.hasLooseBVars && !pf.hasMVar do
    throwError "Original same fixed-marked ordinary rule theorem not closed"
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalSecondSelectedFixedMarkedOrdinaryInnerLayerMaps.actual_original_selected_fixed_marked_ordinary_inner_layer_maps
    levelParams := h.levelParams, type := ty, value := pf })
end
end BiranII.OriginalSecondSelectedFixedMarkedOrdinaryInnerLayerMaps
