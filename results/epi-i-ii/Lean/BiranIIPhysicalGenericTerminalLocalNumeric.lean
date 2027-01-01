import BiranIIPhysicalGenericTerminalWitnessCuts
import BiranIIPhysicalGenericTerminalNumerical

/-! The actual central local fields and actual generic dimension inequality
give the signed beta/gamma/cost payload on the same formal branch.
Only the actual local numerical field is derived here. -/
namespace BiranII.PhysicalGenericTerminalLocalNumeric
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstReesGraphTauLift reesAlgebra
open scoped AlgebraicGeometry
open BiranII.OriginalFirstGluedPhysicalTauChart
open BiranII.OriginalNativePrunedReesRestriction
open BiranII.OriginalGluedPrunedTauParameter BiranII.OriginalGluedPrunedTauParameterLeg
open BiranII.OriginalGluedPrunedTauOpen BiranII.OriginalFirstGluedRelativeGraphSection
open BiranII.OriginalNativeTauTensorForward BiranII.OriginalNativeTauTensorReverse
open BiranII.OriginalNativePrunedTauRatioCartesian BiranII.OriginalRatioPlaneBaseChange
open BiranII.OriginalGluedPrunedTauRelativeRectangle
open BiranII.OriginalGluedPrunedTauRelativeLift
open BiranII.OriginalGluedPrunedTauRelativeProjections
open BiranII.OriginalPrunedTauNativeRelativeMarkedLift
open BiranII.OriginalNativePrunedMarkedLift
open BiranII.OriginalNativePrunedMarkGluedComparison
open BiranII.OriginalFirstGluedGraphArrow
open BiranII.OriginalPrunedTauRelativeSameMarkedSection
open BiranII.OriginalGluedPrunedTauRelativeCartesianOpen
open BiranII.OriginalNativePrunedTauRatioEtale
open BiranII.OriginalNativeRatioSelectedMarkedGraph
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.SelectedEtaleGraphPullback
open BiranII.OriginalPhysicalSelectedNativeRatioGraph
open BiranII.OriginalPhysicalSelectedRatioRosterBranches
open BiranII.OriginalFirstPhysicalSelectedPrincipalAffines
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
open BiranII.OriginalPhysicalSelectedRatioCommonPrincipal
open BiranII.OriginalPhysicalSelectedRatioRosterEtaleVerticalLabels BiranII.OriginalFirstPhysicalSelectedVerticalChart
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalFirstPhysicalSecondSelectedAffineEtale BiranII.OriginalPrincipalChartPhiEtale
open BiranII.OriginalFirstPhysicalSecondSelectedGraphCenterReadback
open BiranII.OriginalFirstPhysicalSecondOwnGraphIdeal
open BiranII.OriginalFirstPhysicalSecondAffineRees BiranII.OriginalFirstPhysicalSecondOwnMarkSplit
open BiranII.OriginalPrincipalRatioGraph
open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
open BiranII.OriginalSecondCenterOwnAffinesCover
open BiranII.OriginalFirstPhysicalSecondSelectedGraphTauRegular
open BiranII.OriginalPhysicalCommonPrincipalEtaleVerticalSecondReesInput
open BiranII.OriginalSecondSelectedVerticalRosterIntegral
open BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalSecondRelativeGlueBase BiranII.SecondRelativeReesFixedDiagram
open BiranII.OriginalSecondRelativeReesPhysicalCharts BiranII.SecondRelativeReesFixedGluing
open BiranII.OriginalSecondRelativeReesBlowup
open BiranII.OriginalPhysicalSamePrincipalSelectedRoster BiranII.OriginalPreprunedUnitDenominator
open BiranII.OriginalPhysicalCommonGraphSetup BiranII.OriginalPhysicalSamePrincipalPreprunedRoster
open BiranII.OriginalFirstRelativeProperEtale
open BiranII.OriginalPhysicalSelectedFamilyFromAffineMarks
open BiranII.OriginalSecondSelectedCentralFixedOuterDerivedCorner
open BiranII.OriginalFirstPrebaseFixedGeometricOuterDirectionSelection
open BiranII.OriginalSecondPhysicalFamilyFlat BiranII.OriginalSecondPhysicalFamilyProper
open BiranII.OriginalFirstPhysicalSelectedVerticalCutIso BiranII.OriginalFirstPhysicalVerticalLabel
open BiranII.OriginalSecondRelativeReesPhysicalCut BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.NativeCentralCornerFromSelectedVerticalJets BiranII.NativeCentralMultiSeam BiranII.NativeCanonicalGammaJetComparison
open BiranII.NativeSelectedClosedLineLinearEqualizer
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
open BiranII.OriginalFirstPrebaseSurfaceZeroSection BiranII.OriginalFirstPlaneCoordinateWitness
open BiranII.ProjectiveLabelledHyperplaneMap BiranII.NativeCentralFixedOuterLayerMap
open BiranII.NativeSelectedMarkedDirectionCorner BiranII.NativeTopJetTraceMotion
open LinearMap Module
open BiranII.OriginalPhysicalSelectedFamilyFixedGeometricCorner
open BiranII.OriginalSecondFormalSelectedGenericJetUpper
open BiranII.OriginalPrincipalFormalBranchSameResidue BiranII.OriginalFirstPrebaseStrictIntegral BiranII.NativeWeightedLineKernel
open Lean Lean.Meta Lean.Elab Lean.Elab.Term Lean.Elab.Command
open BiranII.PhysicalGenericTerminalCuts BiranII.PhysicalGenericTerminalFormal
open BiranII.PhysicalGenericTerminalNumerical
set_option autoImplicit false

open BiranII.PhysicalGenericTerminalWitnessCuts

run_cmd do
  let .defnInfo d ← getConstInfo terminalSchema | throwError "Expected original terminal"
  let (actualType,proof) ← liftTermElabM <| withExactTerminalGenericFields fun xs _ _ =>
    withActualTerminalLocalMaps xs fun ys => do
      let out ← elabActualTerminalTerm (Unhygienic.run `(term|
        let _ : Tη.Over (Spec (CommRingCat.of Kη)) := ⟨rη⟩
        let _ : Zk.Over (Spec (CommRingCat.of k)) := ⟨rZ⟩
        let evη := nativeGroundWeightedTupleEval Kη sH (fun aa => (mη aa).ker) nH
          ((Scheme.Modules.pullback toYη).obj D₀)
        let d : ℕ := Module.finrank k Γ(Mcentral,⊤)
        let n : ℕ := Module.finrank Kη (LinearMap.ker evη)
        actual_physical_terminal_numeric_transport HOld c₀ cTrue β₀ γ₀ βActual γActual
          (fun i => Module.finrank k (LinearMap.ker (nativeCentralVerticalMap k Isel Jsel Mcentral i)))
          d n hLocal hCorner hUpper))
      let actualType ← mkForallFVars ys (← inferType out) (generalizeNondepLet := false)
      let proof ← mkLambdaFVars ys out (generalizeNondepLet := false)
      pure (actualType,proof)
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.PhysicalGenericTerminalLocalNumeric.actual_physical_generic_terminal_local_numeric
    levelParams := d.levelParams
    type := actualType
    value := proof })
end BiranII.PhysicalGenericTerminalLocalNumeric
