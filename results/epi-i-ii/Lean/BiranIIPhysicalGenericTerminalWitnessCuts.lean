import BiranIIPhysicalGenericTerminalFormalUpper

/-! Exact raw decomposition and introduction of the current actual formal branch output and the
original terminal proposition. This code only constructs kernel-checked terms, retaining every
original witness and every field. -/
namespace BiranII.PhysicalGenericTerminalWitnessCuts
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
set_option autoImplicit false


private def genericWitnessNames : Array Name := #[`eT,`mη]
private def genericFieldNames : Array Name :=
  #[`hTground,`hTY,`hmη,`hDisj,`hProd,`hLineKer,`hKerFin]

private partial def withGenericFields (a t : Expr) (xs args : Array Expr)
    (nw nf : Nat)
    (k : Array Expr → Array Expr → Expr → TermElabM (Expr × Expr)) :
    TermElabM (Expr × Expr) := do
  match a.consumeMData with
  | .letE n ty val body _ =>
    withLetDecl (Name.str `terminalFormalLocal n.eraseMacroScopes.toString) ty val fun x =>
      withGenericFields (body.instantiate1 x) t (xs.push x) args nw nf k
  | a =>
    if a.getAppFn.isConstOf ``Exists then
      unless nw < genericWitnessNames.size do throwError "Unexpected actual formal witness"
      let aa := a.getAppArgs
      let .lam _ ty body _ := aa[1]!.consumeMData
        | throwError "Expected actual formal witness"
      withLocalDeclD genericWitnessNames[nw]! ty fun x =>
        withGenericFields (body.instantiate1 x) t (xs.push x) (args.push x) (nw+1) nf k
    else if nf < genericFieldNames.size then
      unless a.getAppFn.isConstOf ``And do throwError "Expected actual formal field"
      let aa := a.getAppArgs
      withLocalDeclD genericFieldNames[nf]! aa[0]! fun x =>
        withGenericFields aa[1]! t (xs.push x) (args.push x) nw (nf+1) k
    else
      unless nw == genericWitnessNames.size do throwError "Missing actual formal witnesses"
      withLocalDeclD `hUpper a fun x => k (xs.push x) (args.push x) t

private def actualGenericApp (args : Array Expr) : TermElabM Expr := do
  let generic ← getConstInfo ``BiranII.PhysicalGenericTerminalFormal.actual_physical_generic_terminal_same_branch_upper
  unless args.size ≥ 9 do throwError "Missing original formal prefix"
  pure (mkAppN (mkConst generic.name (generic.levelParams.map Level.param))
    (args.extract 0 (args.size-9)))

def withExactTerminalGenericFields
    (k : Array Expr → Array Expr → Expr → TermElabM (Expr × Expr)) :
    TermElabM (Expr × Expr) := do
  withExactTerminalCut 39 25 fun xs args a target =>
    withLocalDeclD `hCorner a fun hCorner =>
      withActualTerminalFormalBranch (xs.push hCorner) fun ys => do
        let g ← actualGenericApp args
        withGenericFields (← inferType g) target ys (args.push hCorner) 0 0 k

private partial def eliminateGeneric (a t proof : Expr) (args : Array Expr)
    (nw nf : Nat) (next : Name) : MetaM Expr := do
  match a.consumeMData with
  | .letE _ _ val body _ => eliminateGeneric (body.instantiate1 val) t proof args nw nf next
  | a =>
    if a.getAppFn.isConstOf ``Exists then
      unless nw < genericWitnessNames.size do throwError "Unexpected actual formal witness"
      let aa := a.getAppArgs
      let .lam _ ty body _ := aa[1]!.consumeMData
        | throwError "Expected actual formal witness"
      withLocalDeclD genericWitnessNames[nw]! ty fun x =>
        withLocalDeclD `actualFormalRest (body.instantiate1 x) fun hx => do
          let out ← eliminateGeneric (body.instantiate1 x) t hx (args.push x) (nw+1) nf next
          let br ← mkLambdaFVars #[x,hx] out
          pure (mkAppN (mkConst ``Exists.elim [← getLevel ty]) #[aa[0]!,aa[1]!,t,proof,br])
    else if nf < genericFieldNames.size then
      unless a.getAppFn.isConstOf ``And do throwError "Expected actual formal field"
      let aa := a.getAppArgs
      let hl := mkAppN (mkConst ``And.left) #[aa[0]!,aa[1]!,proof]
      let hr := mkAppN (mkConst ``And.right) #[aa[0]!,aa[1]!,proof]
      eliminateGeneric aa[1]! t hr (args.push hl) nw (nf+1) next
    else
      unless nw == genericWitnessNames.size do throwError "Missing actual formal witnesses"
      let n ← getConstInfo next
      pure (mkAppN (mkConst next (n.levelParams.map Level.param)) (args.push proof))

def proveTerminalFromActualGenericFields (next : Name) : TermElabM (Expr × Expr) := do
  withExactTerminalCut 39 25 fun xs args a target =>
    withLocalDeclD `hCorner a fun hCorner =>
      withActualTerminalFormalBranch (xs.push hCorner) fun ys => do
        let generic ← actualGenericApp args
        let out ← eliminateGeneric (← inferType generic) target generic (args.push hCorner) 0 0 next
        let actualType ← mkForallFVars (xs.push hCorner) target (generalizeNondepLet := false)
        let proof ← mkLambdaFVars ys out (generalizeNondepLet := false)
        pure (actualType,proof)

/-- Introduce the exact raw original witnesses and conjunction fields,
using only the constructors with their original literal types. -/
partial def packExactTerminalFields (t : Expr) (vals : Array Expr) (i : Nat) : MetaM Expr := do
  if i+1 == vals.size then return vals[i]!
  unless i < vals.size do throwError "Missing exact terminal field"
  match t.consumeMData with
  | .letE _ _ val body _ => packExactTerminalFields (body.instantiate1 val) vals i
  | t =>
    if t.getAppFn.isConstOf ``Exists then
      let aa := t.getAppArgs
      let .lam _ ty body _ := aa[1]!.consumeMData | throwError "Expected literal terminal witness"
      let out ← packExactTerminalFields (body.instantiate1 vals[i]!) vals (i+1)
      pure (mkAppN (mkConst ``Exists.intro [← getLevel ty]) #[aa[0]!,aa[1]!,vals[i]!,out])
    else if t.getAppFn.isConstOf ``And then
      let aa := t.getAppArgs
      let out ← packExactTerminalFields aa[1]! vals (i+1)
      pure (mkAppN (mkConst ``And.intro) #[aa[0]!,aa[1]!,vals[i]!,out])
    else throwError "Unexpected literal terminal field {i}"

def withActualTerminalLocalMaps (xs : Array Expr)
    (k : Array Expr → TermElabM (Expr × Expr)) : TermElabM (Expr × Expr) := do
  let g ← elabActualTerminalTerm (Unhygienic.run `(term| Spec.map
    (CommRingCat.ofHom (algebraMap (PowerSeries k) Kη)) ≫ l))
  withLetDecl `gη (← inferType g) g fun gx => do
    let T ← elabActualTerminalTerm (Unhygienic.run `(term| pullback pE gη))
    withLetDecl `Tη (← inferType T) T fun tx => do
      let f ← elabActualTerminalTerm (Unhygienic.run `(term| pullback.fst pE gη))
      withLetDecl `fη (← inferType f) f fun fx => do
        let r ← elabActualTerminalTerm (Unhygienic.run `(term| pullback.snd pE gη))
        withLetDecl `rη (← inferType r) r fun rx => do
          let pZ ← elabActualTerminalTerm (Unhygienic.run `(term|
            (fη ≫ pullback.fst pX E.ι) ≫ q₀))
          withLetDecl `pZη (← inferType pZ) pZ fun pz => do
            let toY ← elabActualTerminalTerm (Unhygienic.run `(term| pZη ≫ toYOld))
            withLetDecl `toYη (← inferType toY) toY fun y => k (xs ++ #[gx,tx,fx,rx,pz,y])

end BiranII.PhysicalGenericTerminalWitnessCuts
