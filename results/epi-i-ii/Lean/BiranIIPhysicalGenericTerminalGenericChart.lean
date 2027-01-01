import BiranIIPhysicalGenericTerminalWitnessCuts
import BiranIIPhysicalGenericTerminalNumerical

/-! Actual ground coefficient factor on the same chosen formal branch,
for every original marked label. The exact kernel telescope exposes the
actual formal witnesses; central numeric repacking is separate. -/
namespace BiranII.PhysicalGenericTerminalGenericChart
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
      let prop ← elabActualTerminalTerm (Unhygienic.run `(term|
        ∀ (aa : Σ i, Marks i), ∃ φ : A aa.1 →ₐ[k] Kη,
          mη aa ≫ toYη = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ v aa.1))
      let out ← elabActualTerminalTerm (Unhygienic.run `(term| by
        have hToYOver : toYη ≫ π = rη ≫ aη := by
          calc
            _ = (eT.hom ≫ pullback.fst π aη) ≫ π := congrArg (· ≫ π) hTY.symm
            _ = eT.hom ≫ (pullback.fst π aη ≫ π) := Category.assoc _ _ _
            _ = eT.hom ≫ (pullback.snd π aη ≫ aη) :=
              congrArg (eT.hom ≫ ·) (pullback.condition (f := π) (g := aη))
            _ = (eT.hom ≫ pullback.snd π aη) ≫ aη := (Category.assoc _ _ _).symm
            _ = _ := congrArg (· ≫ aη) hTground
        intro aa
        let u : Spec (CommRingCat.of Kη) ⟶ Spec (CommRingCat.of (A aa.1)) :=
          gη ≫ E.ι ≫ Spec.map (CommRingCat.ofHom
            ((M aa.1 aa.2).graph.comp (Polynomial.C : A aa.1 →+* Polynomial (A aa.1))))
        have hU : mη aa ≫ toYη = u ≫ v aa.1 := by
          have hM := BiranII.OriginalSecondBaseChangedMarkSurfaceReadback.actual_original_second_base_changed_mark_surface_readback
            (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
            (hI := hI) (avoid := avoid) (owns := owns) t r.hom M E gη aa (mη aa) (hmη aa).1
          have hM' : mη aa ≫ toYη = gη ≫ E.ι ≫
              Spec.map (CommRingCat.ofHom
                ((M aa.1 aa.2).graph.comp (Polynomial.C : A aa.1 →+* Polynomial (A aa.1)))) ≫ v aa.1 := hM
          simpa only [u,Category.assoc] using hM'
        exact BiranII.NativeGroundAffineMarkedCoefficient.actual_native_ground_affine_mark_factor
          π (v aa.1) (hv aa.1) rη toYη hToYOver (mη aa) (hmη aa).2.1 u hU)) (some prop)
      let actualType ← mkForallFVars ys prop (generalizeNondepLet := false)
      let proof ← mkLambdaFVars ys out (generalizeNondepLet := false)
      pure (actualType,proof)
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.PhysicalGenericTerminalGenericChart.actual_physical_generic_terminal_chart_factors
    levelParams := d.levelParams
    type := actualType
    value := proof })
end BiranII.PhysicalGenericTerminalGenericChart
