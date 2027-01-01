import BiranIIOriginalSecondBaseChangedMarkSurfaceReadback
import BiranIINativeGroundAffineMarkedCoefficient
import BiranIIOriginalPhysicalSelectedFamilyFixedGeometricCorner
import BiranIIOriginalSecondFormalSelectedGenericJetUpper
import BiranIIOriginalPrincipalFormalBranchSameResidue
/-! The one true common principal base, original second center, actual chosen
own affines and their coefficient-wise regularity, all chosen jointly. -/
namespace BiranII.OriginalPhysicalSelectedFamilyGenericInterpolationUpperStatement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstReesGraphTauLift reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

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

universe w'
variable {Marks : ι → Type w'}



open BiranII.OriginalPhysicalSelectedNativeRatioGraph

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalPhysicalSelectedRatioRosterBranches
open BiranII.OriginalFirstPhysicalSelectedPrincipalAffines
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen

private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)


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
/-! One actual original family from prescribed affine marked directions:
proper and flat on the same common principal base E, true selected k
central scheme with all original components integral where required,
and genuine derived central-fibre corner bound on the literal weighted
line. No independent selection of a different V or α. -/

open BiranII.OriginalFirstPrebaseSurfaceZeroSection BiranII.OriginalFirstPlaneCoordinateWitness
open BiranII.ProjectiveLabelledHyperplaneMap BiranII.NativeCentralFixedOuterLayerMap
open BiranII.NativeSelectedMarkedDirectionCorner BiranII.NativeTopJetTraceMotion
open LinearMap Module
local notation "zOld" => (parameterZero (k := k))
local notation "mOld" => (pullback.fst Pu zOld)
local notation "uOld" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "sOld" => (originalFirstPrebaseSurfaceZeroSection π)
local notation "markOld" i:arg => (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i)


open BiranII.OriginalPhysicalSelectedFamilyFixedGeometricCorner
open BiranII.OriginalSecondFormalSelectedGenericJetUpper
open BiranII.OriginalPrincipalFormalBranchSameResidue BiranII.OriginalFirstPrebaseStrictIntegral BiranII.NativeWeightedLineKernel
set_option linter.unusedVariables false in
def actual_original_physical_selected_family_generic_interpolation_upper_statement
    [Finite (Σ i, Marks i)] [IsSeparated π] [IsIntegral Y] [CharZero k] [Fintype ι] [DecidableEq ι] [DecidableEq (Σ i, Marks i)]
    (hY : IsProper π)
    (coord : ∀ i, AxisPolynomial k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
      (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i)).toRingHom =
      Ideal.span (Set.range fun j : Fin 2 => coord i (MvPolynomial.X j)))
    [hCoord : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom))]
    (P₀ : ∀ i, Marks i → k × k) (hP₀ : ∀ i, Function.Injective (P₀ i))
    (sH : Finset (Σ i, Marks i)) (nH : (Σ i, Marks i) → ℕ) (nV : ι → ℕ)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀)
    (hFinite : let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩; Module.Finite k Γ(D₀,⊤)) : Prop :=
    let _ : ∀ i, Finite (Marks i) := fun i =>
      Finite.of_injective (fun mm => (⟨i,mm⟩ : Σ j, Marks j)) (by
        intro a b h
        exact eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    let _ : ∀ i, Fintype (Marks i) := fun i => Fintype.ofFinite (Marks i)
    let FOwn : ∀ i, Finset (Marks i) := fun i => Finset.univ.filter
      (fun mm => (⟨i,mm⟩ : Σ j, Marks j) ∈ sH)
    let hWeight (i : ι) : Marks i → ℕ := fun mm => nH ⟨i,mm⟩
    let _ : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
    let sVold : Finset ι := Finset.univ
    let Uold : (pullback Pu zOld).Opens := uOld ⁻¹ᵁ (sOld ⁻¹ᵁ Wb)
    let JstrOld : (Zb).IdealSheafData := (Uold.ι ≫ mOld).ker
    let toYOld : Zb ⟶ Y := proj ≫ pullback.fst π (originalParameterProjection k)
    let _ : JstrOld.subscheme.Over (Spec (CommRingCat.of k)) := ⟨(JstrOld.subschemeι ≫ toYOld) ≫ π⟩
    let HOld (T : Finset ι) : ℤ :=
      let JV : (Zb).IdealSheafData := ∏ b ∈ sVold, ((markOld b).ker.comap proj) ^
        (nV b + if b ∈ T then 1 else 0)
      let N : JstrOld.subscheme.Modules := siteTensor
        ((Scheme.Modules.pullback (JstrOld.subschemeι ≫ toYOld)).obj D₀)
        ((Scheme.Modules.pullback JstrOld.subschemeι).obj JV.sheaf)
      (Module.finrank k Γ(N,⊤) : ℤ)
    let β₀ (i : ι) : ℕ := Module.finrank k (LinearMap.ker
      (atSites (fun a : FOwn i => hWeight i a.val) (fun a : FOwn i => P₀ i a.val) (nV i)))
    let γ₀ (i : ι) : ℕ := Module.finrank k (Targets k (fun a : FOwn i => hWeight i a.val) ⧸
      LinearMap.range (atSites (fun a : FOwn i => hWeight i a.val)
        (fun a : FOwn i => P₀ i a.val) (nV i+1)))
    let c₀ (i : ι) : ℤ := (codim (range (selectedMovedTrace FOwn hWeight P₀ nV i)) : ℤ)
    let Kη := FractionRing (PowerSeries k)
    let aη := Spec.map (CommRingCat.ofHom (algebraMap k Kη))
    let Yη := CategoryTheory.Limits.pullback π aη
    ∃ (Tη : Scheme.{u}) (eT : Tη ≅ Yη)
      (rη : Tη ⟶ Spec (CommRingCat.of Kη)) (toYη : Tη ⟶ Y)
      (mη : (Σ i, Marks i) → (Spec (CommRingCat.of Kη) ⟶ Tη)),
      eT.hom ≫ pullback.snd π aη = rη ∧ eT.hom ≫ pullback.fst π aη = toYη ∧
      (∀ a, mη a ≫ rη = 𝟙 (Spec (CommRingCat.of Kη)) ∧ IsClosedImmersion (mη a)) ∧
      (∀ a, ∃ φ : A a.1 →ₐ[k] Kη,
        mη a ≫ toYη = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ v a.1) ∧
      Pairwise (fun a b => Disjoint (((mη a).ker).support : Set ↥Tη) (((mη b).ker).support : Set ↥Tη)) ∧
      let _ : Tη.Over (Spec (CommRingCat.of Kη)) := ⟨rη⟩
      let Qη := (Scheme.Modules.pullback toYη).obj D₀
      let evη := nativeGroundWeightedTupleEval Kη sH (fun a => (mη a).ker) nH Qη
      ∃ (Zk : Scheme.{u}) (rZ : Zk ⟶ Spec (CommRingCat.of k))
        (Mcentral : Zk.Modules) (Isel : Zk.IdealSheafData) (Jsel : ι → Zk.IdealSheafData)
        (Bsel : ι → Scheme.{u}) (rB : ∀ i, Bsel i ⟶ Spec (CommRingCat.of k))
        (Mlocal : ∀ i, (Bsel i).Modules),
        let _ : Zk.Over (Spec (CommRingCat.of k)) := ⟨rZ⟩
        (∀ i, Module.finrank k (LinearMap.ker (nativeCentralVerticalMap k Isel Jsel Mcentral i)) = β₀ i ∧
          (let _ : (Bsel i).Over (Spec (CommRingCat.of k)) := ⟨rB i⟩
           Module.finrank k (Cohomology (Mlocal i) 1) = γ₀ i)) ∧
        Module.Finite Kη (LinearMap.ker evη) ∧
        ∃ u : ℤ, bestCorner HOld c₀ Finset.univ ∅ u ∧
          (Module.finrank k Γ(Mcentral,⊤) : ℤ) = u + ∑ i, (β₀ i : ℤ) ∧
          (Module.finrank Kη (LinearMap.ker evη) : ℤ) ≤ u + ∑ i, (β₀ i : ℤ)
end
end BiranII.OriginalPhysicalSelectedFamilyGenericInterpolationUpperStatement
