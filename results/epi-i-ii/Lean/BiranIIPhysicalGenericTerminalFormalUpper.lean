import BiranIIPhysicalGenericTerminalCuts

/-! Choose the actual formal branch from the exact original selected
alpha/residue proof, and consume the already checked actual generic
weighted jet theorem on that branch. The branch is a definitional
choice from the checked witness, not an additional premise. -/
namespace BiranII.PhysicalGenericTerminalFormal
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
open BiranII.PhysicalGenericTerminalCuts
set_option autoImplicit false

/-! Quotation in a command definition carries macro scopes. These
local names are the explicitly opened original kernel telescope, not
macro-generated binders. Preserve source locations and global pre-resolution
while erasing only the quotation scopes; Lean then resolves the real locals
and checks the resulting term against the same exact dependent types. -/
private partial def actualTerminalLocalSyntax : Syntax → Syntax
  | .ident info raw n pre => .ident info raw n.eraseMacroScopes pre
  | .node info kind kids => .node info kind (kids.map actualTerminalLocalSyntax)
  | s => s

def elabActualTerminalTerm (s : Syntax) (expected : Option Expr := none) : TermElabM Expr := do
  let x ← elabTermEnsuringType (actualTerminalLocalSyntax s) expected
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars x

def withActualTerminalFormalBranch (xs : Array Expr)
    (k : Array Expr → TermElabM (Expr × Expr)) : TermElabM (Expr × Expr) := do
  let branch ← elabActualTerminalTerm (Unhygienic.run `(term| actual_original_principal_formal_branch_same_selected_residue
    k R β r hEt hβr δ hδ K sZero α hPoint))
  withLetDecl `formalBranch (← inferType branch) branch fun b => do
    let l ← elabActualTerminalTerm (Unhygienic.run `(term| Classical.choose (Classical.choose_spec formalBranch)))
    withLetDecl `l (← inferType l) l fun l' => do
      let hResidue ← elabActualTerminalTerm (Unhygienic.run `(term| (Classical.choose_spec (Classical.choose_spec formalBranch)).2.2.2.1))
      withLetDecl `hlResidue (← inferType hResidue) hResidue fun hR => do
        let hβ ← elabActualTerminalTerm (Unhygienic.run `(term| (Classical.choose_spec (Classical.choose_spec formalBranch)).2.2.2.2))
        withLetDecl `hlβ (← inferType hβ) hβ fun hB => do
          let hParam ← elabActualTerminalTerm (Unhygienic.run `(term| (show (l ≫ E.ι) ≫ originalGluedCommonParameter (k := k) t = Spec.map
              (CommRingCat.ofHom (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PowerSeries k) PowerSeries.X)) from by
            rw [← hRead]
            exact hlβ)))
          withLetDecl `hlParameter (← inferType hParam) hParam fun hP =>
            k (xs ++ #[b,l',hR,hB,hP])

run_cmd do
  let .defnInfo d ← getConstInfo terminalSchema | throwError "Expected original literal terminal"
  let (actualType,proof) ← liftTermElabM <| withExactTerminalCut 34 21 fun xs _ _ _ =>
    withActualTerminalFormalBranch xs fun ys => do
      let hOldInt ← elabActualTerminalTerm (Unhygienic.run `(term| (actual_original_first_prebase_strict_integral_and_off_mark
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hCoord).1))
      withLetDecl `hOldInt (← inferType hOldInt) hOldInt fun hO => do
        let actualGeneric ← elabActualTerminalTerm (Unhygienic.run `(term| actual_original_second_formal_selected_generic_jet_upper
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) t r.hom M h0 E hEtBase hPointE hProper hY
          l hlParameter hGood coord hKer hCoord sH nH dir hr hAxes nV D₀ hD₀ V' hOwn hForeign
          (fun aa => by obtain ⟨φ,_hCart,hJ,hC,hEtφ,hF⟩ := (hEach aa).1; exact ⟨φ,hJ,hC,hEtφ,hF⟩)
          (fun aa n => (hEach aa).2.1 n) (fun aa => (hEach aa).2.2)
          α hα hPoint hOpen hFlat hlResidue hOldInt hFinOld))
        let actualType ← mkForallFVars (ys.push hO) (← inferType actualGeneric)
          (generalizeNondepLet := false)
        let proof ← mkLambdaFVars (ys.push hO) actualGeneric (generalizeNondepLet := false)
        pure (actualType,proof)
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.PhysicalGenericTerminalFormal.actual_physical_generic_terminal_same_branch_upper
    levelParams := d.levelParams
    type := actualType
    value := proof })

end BiranII.PhysicalGenericTerminalFormal
