import BiranIIOriginalPhysicalSelectedFamilyFixedCornerTail
/-! The one true common principal base, original second center, actual chosen
own affines and their coefficient-wise regularity, all chosen jointly. -/
namespace BiranII.PhysicalCornerOldSelectionForFinal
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
local notation "embOld" i:arg => (pullback.fst uOld (p i) ≫ mOld)
local notation "markOld" i:arg => (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i)

theorem actual_physical_corner_old_selection_for_final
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
    (hFinite : let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩; Module.Finite k Γ(D₀,⊤)) :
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
    let GPold := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
    let PPlaneOld : Scheme.{u} := Proj GPold
    let Uold : (pullback Pu zOld).Opens := uOld ⁻¹ᵁ (sOld ⁻¹ᵁ Wb)
    let JstrOld : (Zb).IdealSheafData := (Uold.ι ≫ mOld).ker
    let JrealOld (i : ι) := JstrOld.comap (embOld i)
    let jOld : (BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingLine k) ⟶ PPlaneOld := projectiveLabelledHyperplane (k := k) (none : Option (Fin 2))
    let JwOld : (Zb).IdealSheafData := ∏ b ∈ sVold, ((markOld b).ker.comap proj) ^ nV b
    let toYOld : Zb ⟶ Y := proj ≫ pullback.fst π (originalParameterProjection k)
    let baseOld (i : ι) := (JrealOld i).subschemeι ≫ pullback.snd uOld (p i)
    let MpreOld : JstrOld.subscheme.Modules := siteTensor
      ((Scheme.Modules.pullback (JstrOld.subschemeι ≫ toYOld)).obj D₀)
      ((Scheme.Modules.pullback JstrOld.subschemeι).obj JwOld.sheaf)
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : JstrOld.subscheme.Over (Spec (CommRingCat.of k)) := ⟨(JstrOld.subschemeι ≫ toYOld) ≫ π⟩
    ∃ (rOld : ∀ i, (JrealOld i).subscheme ⟶ JstrOld.subscheme)
      (ePold : ∀ i, pullback uOld (p i) ≅ PPlaneOld)
      (eRold : ∀ i, (JrealOld i).subscheme ≅ (BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingLine k))
      (eTraceOld : ∀ i, (Scheme.Modules.pullback (rOld i)).obj MpreOld ≅
        (Scheme.Modules.pullback (eRold i).hom).obj (BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingTwist k (nV i : ℤ)))
      (hGeomOld : ∀ i,
        IsPullback (JrealOld i).subschemeι (rOld i) (embOld i) JstrOld.subschemeι ∧
        rOld i ≫ (JstrOld.subschemeι ≫ toYOld) = baseOld i ≫ p i ∧
        OriginalFirstPlaneCoordinates
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) i (coord i) (hKer i) (ePold i) ∧
        (ePold i).hom ≫ Proj.toSpecCoeff (R := k) GPold = pullback.snd uOld (p i) ∧
        IsPullback (JrealOld i).subschemeι (eRold i).hom (ePold i).hom jOld ∧
        (eRold i).hom ≫ BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingGround k = baseOld i)
      (hFin : Module.Finite k Γ(MpreOld,⊤)),
      let _ : Module.Finite k Γ(MpreOld,⊤) := hFin
      let rFixed (i : ι) : Γ(MpreOld,⊤) →ₗ[k] Layer k (nV i) := by
        let _ : (JrealOld i).subscheme.Over (Spec (CommRingCat.of k)) := ⟨baseOld i⟩
        let _ : (rOld i).IsOver (Spec (CommRingCat.of k)) := ⟨by
          change rOld i ≫ (JstrOld.subschemeι ≫ toYOld) ≫ π = baseOld i
          rw [← Category.assoc, (hGeomOld i).2.1, Category.assoc, hbase, Category.comp_id]⟩
        exact nativeFixedOldAttachingLayerMap k (rOld i) MpreOld (nV i) (eRold i)
          (hGeomOld i).2.2.2.2.2 (eTraceOld i)
      let HOld (T : Finset ι) : ℤ :=
        let JV : (Zb).IdealSheafData := ∏ b ∈ sVold, ((markOld b).ker.comap proj) ^
          (nV b + if b ∈ T then 1 else 0)
        let N : JstrOld.subscheme.Modules := siteTensor
          ((Scheme.Modules.pullback (JstrOld.subschemeι ≫ toYOld)).obj D₀)
          ((Scheme.Modules.pullback JstrOld.subschemeι).obj JV.sheaf)
        (Module.finrank k Γ(N,⊤) : ℤ)
      (∀ T : Finset ι, outerCount rFixed T = HOld T) ∧
      ∃ P : ∀ i, Marks i → k × k,
        (∀ i, Function.Injective (P i)) ∧
        (∀ i a, P₀ i a ≠ 0 → P i a ≠ 0) ∧
        (∀ i : ι, ∃ a b t : k, ∃ ht : t ≠ 0,
          P i = movedJetMarks (P₀ i) a b t ht) ∧
        (∀ i, codim (range (selectedMovedTrace FOwn hWeight P nV i)) =
          codim (range (selectedMovedTrace FOwn hWeight P₀ nV i))) ∧
        (∀ i : ι,
          Module.finrank k (ker (atSites (fun a : FOwn i => hWeight i a.val) (fun a : FOwn i => P i a.val) (nV i))) =
            Module.finrank k (ker (atSites (fun a : FOwn i => hWeight i a.val) (fun a : FOwn i => P₀ i a.val) (nV i))) ∧
          Module.finrank k (Targets k (fun a : FOwn i => hWeight i a.val) ⧸
            range (atSites (fun a : FOwn i => hWeight i a.val) (fun a : FOwn i => P i a.val) (nV i+1))) =
            Module.finrank k (Targets k (fun a : FOwn i => hWeight i a.val) ⧸
            range (atSites (fun a : FOwn i => hWeight i a.val) (fun a : FOwn i => P₀ i a.val) (nV i+1)))) ∧
        bestCorner HOld
          (fun i : ι => (codim (range (selectedMovedTrace FOwn hWeight P₀ nV i)) : ℤ))
          Finset.univ ∅
          (finrank k (accepted rFixed (fun i : ι => range (selectedMovedTrace FOwn hWeight P nV i)) Finset.univ) : ℤ) := by
  classical
  intro finiteMarks fintypeMarks FOwn hWeight infK sVold GPold PPlaneOld
    Uold JstrOld JrealOld jOld JwOld toYOld baseOld MpreOld overY overOld
  let _ : Infinite k := infK
  let _ : ∀ i, Finite (Marks i) := finiteMarks
  let _ : ∀ i, Fintype (Marks i) := fintypeMarks
  let _ : Y.Over (Spec (CommRingCat.of k)) := overY
  let _ : JstrOld.subscheme.Over (Spec (CommRingCat.of k)) := overOld
  have hProperOld : IsProper Pu :=
    actual_original_first_glued_to_parameter_isProper_of_etale
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hY coord hCoord
  exact actual_original_first_prebase_fixed_geometric_outer_direction_selection
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) D₀ hD₀ nV hProperOld coord hKer hCoord
        FOwn hWeight P₀ hP₀ hFinite
end
end BiranII.PhysicalCornerOldSelectionForFinal
