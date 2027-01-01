import BiranIIOriginalSecondSelectedFixedMarkedOrdinaryInnerLayerMaps
import Lean.Elab.Command

namespace BiranII.OriginalSecondSelectedFixedMarkedOrdinaryInnerLayerMaps.Literal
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

open BiranII.OriginalSecondSelectedFixedMarkedOrdinaryInnerLayerMaps
def LiteralNativeFixedMarkedOrdinaryLayerConclusion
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

set_option maxRecDepth 4096 in
run_cmd do
  let h ← getConstInfo ``BiranII.OriginalSecondSelectedFixedMarkedLayerMaps.actual_original_selected_fixed_marked_layer_maps
  let ty ← liftTermElabM <| exactFixedTail h.type ``BiranII.OriginalSecondSelectedFixedMarkedLayerMaps.NativeFixedMarkedLayerConclusion ``BiranII.OriginalSecondSelectedFixedMarkedOrdinaryInnerLayerMaps.Literal.LiteralNativeFixedMarkedOrdinaryLayerConclusion
  -- The original source theorem is the independently fixed A raw binder authority.
  -- Only the final native conclusion is replaced with the literal independently typed rule.
  -- Read the statement from its declared type.
  let p := mkConst ``BiranII.OriginalSecondSelectedFixedMarkedOrdinaryInnerLayerMaps.actual_original_selected_fixed_marked_ordinary_inner_layer_maps (h.levelParams.map Level.param)
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalSecondSelectedFixedMarkedOrdinaryInnerLayerMaps.Literal.literal_actual_original_selected_fixed_marked_ordinary_inner_layer_maps
    levelParams := h.levelParams, type := ty, value := p })
end
end BiranII.OriginalSecondSelectedFixedMarkedOrdinaryInnerLayerMaps.Literal
