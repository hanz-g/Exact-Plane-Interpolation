import BiranIIOriginalPhysicalSelectedFamilyFromAffineMarks
import BiranIIOriginalSecondSelectedCentralFixedOuterDerivedCorner
import BiranIIOriginalFirstPrebaseFixedGeometricOuterDirectionSelection
import BiranIIOriginalSecondPhysicalFamilyFlat
import BiranIIOriginalSecondPhysicalFamilyProper

/-! The one true common principal base, original second center, actual chosen
own affines and their coefficient-wise regularity, all chosen jointly. -/
namespace AuditBiranIIOriginalPhysicalSelectedFamilyFixedGeometricCornerLiteral
open BiranII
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

local notation "Xb" => (pullback π (originalParameterProjection k))
local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "Ub" => (fun (i : ι) => Subtype.val (originalFirstCenterAffineRange
  (v := v i) (π := π) (hv := hv i)))
local notation "tag" i:arg => (FirstCenterTag.marked (U := Ub) (W := Wb) i)
local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))
local notation "jb" i:arg => (originalSurfaceAffineParameterMap (v := v i) (π := π) (hv := hv i))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "leg" i:arg => (originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i))
local notation "Gri" i:arg => (grade (Jb i))
local notation "Hi" i:arg h:arg => (HomogeneousLocalization.Away (Gri i) (reesAlgebra.monomialDegreeOne h))
local notation "tauι" i:arg h:arg => (Proj.awayι (Gri i) (reesAlgebra.monomialDegreeOne h)
  (reesAlgebra.monomialDegreeOne_mem_grade h) (by decide : 0 < (1 : ℕ)))

open BiranII.OriginalFirstGluedPhysicalTauChart
open BiranII.OriginalNativePrunedReesRestriction

local notation "chart" => (originalFirstGluedPhysicalTauChart (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

local notation "Hn" i:arg => (Ideal.affineBlowup (Jb i)
  (Polynomial.X : Polynomial (A i)) (Localization.Away (Polynomial.X : Polynomial (A i))))
local notation "Nn" i:arg d:arg => (Localization.Away
  (algebraMap (Polynomial (A i)) (Hn i) (Polynomial.C d)))
local notation "toNative" i:arg hx:arg d:arg =>
  (originalNativePrunedReesRestriction (Jb i) d hx)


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

local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (owns := owns))

local notation "roster" => (originalFirstPhysicalSigmaRosterRelative (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalPhysicalSelectedNativeRatioGraph

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)

open BiranII.OriginalPhysicalSelectedRatioRosterBranches
open BiranII.OriginalFirstPhysicalSelectedPrincipalAffines
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen

private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

local notation "markOn" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "good" => (originalFirstPhysicalSigmaRosterGoodOpen (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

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

local notation "Jcenter" => (originalFirstPhysicalSigmaGoodOpenCenterIdeal (π := π)
  (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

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

set_option linter.unusedVariables false in
def literal_original_physical_selected_family_fixed_geometric_corner_statement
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
          (finrank k (accepted rFixed (fun i : ι => range (selectedMovedTrace FOwn hWeight P nV i)) Finset.univ) : ℤ) ∧
        let dir := nativeSigmaDirectionsFromPairs P
            ∃ (R : CommRingCat.{u}) (β : CommRingCat.of (Polynomial k) ⟶ R) (r : R ⟶ CommRingCat.of k)
              (b : ∀ a : Σ i, Marks i, CommRingCat.of (A a.1) ⟶ R),
              let _ : Algebra k R := (β.hom.comp Polynomial.C).toAlgebra
              let t : R := β.hom Polynomial.X
              ∃ (h0 : Spec.map r ≫ mu t = parameterZero (k := k))
                (M : ∀ i, Marks i → Entry i t r.hom),
                IsProper Pu ∧ Etale (Spec.map β) ∧ Spec.map β = mu t ∧ Etale (mu t) ∧
                  IsLeftRegular t ∧ β ≫ r = CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)) ∧
                  (∀ z : k, r.hom (algebraMap k R z) = z) ∧
                  (∀ a : Σ i, Marks i, (M a.1 a.2).graph = Polynomial.eval₂RingHom (b a).hom t) ∧
                  (∀ (a : Σ i, Marks i) (j : Fin 2),
                    (M a.1 a.2).graph (Polynomial.C (coord a.1 (MvPolynomial.X j))) =
                      (M a.1 a.2).graph Polynomial.X * algebraMap k R (dir a j)) ∧
                ∃ e : Γ(Spec R,⊤),
                  let D : (physicalSecondReesBase R).Opens := (Spec R).basicOpen e
                  Spec.map r (⊥ : PrimeSpectrum k) ∈ D ∧ D ≤ good t r.hom M h0 ∧
                    let S : Scheme.{u} := physicalSecondReesBase R
                    let X₀ : Scheme.{u} := pullback Pu (mu t)
                    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
                    ∃ δ : R,
                      let E : (physicalSecondReesBase R).Opens := PrimeSpectrum.basicOpen δ
                      let inc : E.toScheme ⟶ S := E.ι
                      let X' : Scheme.{u} := pullback pX inc
                      ∃ _hED : E ≤ D, r.hom δ ≠ 0 ∧
                        ∃ hAff : IsAffineOpen E,
                          let _ : IsAffine E.toScheme := hAff
                          ∃ V' : (Σ i, Marks i) → X'.affineOpens,
                            let C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
                            let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
                            let J : X'.IdealSheafData := Jcenter t r.hom M E
                            let Off : X'.Opens := ⟨(J.support : Set ↥X')ᶜ, J.support.isClosed.isOpen_compl⟩
                            let qE : (Σ i, Marks i) → (E.toScheme ⟶ X') := markOn t r.hom M E
                            let pE : X' ⟶ E.toScheme := pullback.snd pX inc
                            let JC : Ideal C := Ideal.span ({uE t} : Set C)
                            let K : CommRingCat.{u} := CommRingCat.of (C ⧸ JC)
                            let jC : C ⟶ K := ConcreteCategory.ofHom (C := CommRingCat) (X := C) (Y := K)
                              (Ideal.Quotient.mk JC)
                            let sZero : Spec K ⟶ E.toScheme := Spec.map jC ≫ E.toScheme.isoSpec.inv
                            let q₀ := pullback.fst Pu (mu t)
                            let c := pullback.fst pX inc ≫ q₀
                            let m₀ := pullback.fst Pu (parameterZero (k := k))
                            let y := originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
                              (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                              (hI := hI) (avoid := avoid) (owns := owns)
                            ∃ (hOwn : ∀ a, (⊤ : E.toScheme.Opens) ≤ (qE a) ⁻¹ᵁ (V' a).val)
                              (_hForeign : ∀ a b, b ≠ a →
                                Disjoint ((V' a).val : Set ↥X') (Set.range (qE b))),
                              (Off ⊔ (⨆ a, (V' a).val) = ⊤) ∧
                              (∀ a b, a ≠ b → (V' a).val ⊓ (V' b).val ≤ Off) ∧
                              (∀ a : Σ i, Marks i,
                                let B : CommRingCat.{u} := Γ(X', (V' a).val)
                                let axis : Fin 2 → C := fun b => uE (algebraMap k R (dir a b))
                                let ev : CommRingCat.of (MvPolynomial (Fin 2) C) ⟶ C :=
                                  secondOwnGraphEvaluation C axis
                                let J2 : Ideal B := originalFirstPhysicalSecondAffineIdeal (π := π)
                                  (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                                  (hI := hI) (avoid := avoid) (owns := owns) t r.hom M E (V' a)
                                let cV : C ⟶ B := originalSecondOwnAffineBaseCoeff (π := π)
                                  (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                                  (hI := hI) (avoid := avoid) (owns := owns) t E (V' a)
                                (∃ φ : MvPolynomial (Fin 2) C →+* B,
                                  IsPullback (Spec.map ((qE a).appLE (V' a).val ⊤ (hOwn a))) (Spec.map (𝟙 C))
                                    (Spec.map (CommRingCat.ofHom φ)) (Spec.map ev) ∧
                                  J2 = (RingHom.ker ev.hom).map φ ∧
                                  φ.comp (MvPolynomial.C : C →+* MvPolynomial (Fin 2) C) = cV.hom ∧ φ.Etale ∧ φ.Flat) ∧
                                (∀ n : ℕ, IsLeftRegular (Ideal.Quotient.mk (J2 ^ n) (cV.hom (uE t)))) ∧
                                (pullback.fst pE sZero).ker.comap (V' a).val.ι =
                                  (((pullback.fst y (p a.1) ≫ m₀).ker).comap c).comap (V' a).val.ι) ∧
                              Etale (E.ι ≫ mu t) ∧
                              Spec.map (CommRingCat.ofHom r.hom) (⊥ : PrimeSpectrum k) ∈ E ∧
                              E ≤ good t r.hom M h0 ∧
                              let U : (Σ i, Marks i) → X'.Opens := fun a => (V' a).val
                              let W : X'.Opens := originalSecondRelativeOffOpen
                                (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                                (hI := hI) (avoid := avoid) (owns := owns) t r.hom M E
                              let DD : ReesChartData U W := originalSecondRelativePhysicalReesChartData
                                (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                                (hI := hI) (avoid := avoid) (owns := owns) t r.hom M E V'
                              let G : GluedSecondRees DD := originalSecondRelativeReesBlowup
                                (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                                (hI := hI) (avoid := avoid) (owns := owns) t r.hom M h0 E V' hOwn _hForeign
                              let F : Scheme.{u} := pullback pE sZero
                              let fCut : F ⟶ X' := pullback.fst pE sZero
                              let fBase : F ⟶ Spec K := pullback.snd pE sZero
                              let gK : CommRingCat.of k ⟶ K :=
                                ConcreteCategory.ofHom (C := CommRingCat) (X := CommRingCat.of k) (Y := K)
                                  ((Ideal.Quotient.mk JC).comp (uE.comp (algebraMap k R)))
                              let Jv (i : ι) : X'.IdealSheafData := ((pullback.fst y (p i) ≫ m₀).ker).comap c
                              ∃ α : K ⟶ CommRingCat.of k,
                                gK ≫ α = 𝟙 (CommRingCat.of k) ∧
                                Spec.map α ≫ (sZero ≫ E.ι) = Spec.map (CommRingCat.ofHom r.hom) ∧
                                IsOpenImmersion (Spec.map α) ∧ Flat (Spec.map α) ∧
                                let L : SecondPhysicalCut G.toFirst fCut := originalSecondRelativeReesPhysicalCut
                                  (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                                  (hI := hI) (avoid := avoid) (owns := owns) t r.hom M h0 E V' hOwn _hForeign
                                let fZ := L.toFirstZero ≫ fBase
                                let Zk : Scheme.{u} := pullback fZ (Spec.map α)
                                let a : Zk ⟶ L.obj := pullback.fst fZ (Spec.map α)
                                let rZ := pullback.snd fZ (Spec.map α)
                                IsProper (G.toFirst ≫ pE) ∧ IsProper fZ ∧
                                  Flat (G.toFirst ≫ pE) ∧ Flat ((G.toFirst ≫ pE) ≫ (E.ι ≫ mu t)) ∧
                                  IsProper rZ ∧
                                let sV : Finset ι := Finset.univ
                                let Ipre := originalFirstPrebaseStrictSurfaceImageIdeal
                                  (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                                  (hI := hI) (avoid := avoid) (owns := owns)
                                let I₀ : F.IdealSheafData := Ipre.comap (fCut ≫ c)
                                let Istrict : L.obj.IdealSheafData := I₀.comap L.toFirstZero
                                let Inv (i : ι) : L.obj.IdealSheafData := ((Jv i).comap G.toFirst).comap L.toTotal
                                let JV : (Zb).IdealSheafData := ∏ i ∈ sV,
                                  (((originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker).comap proj) ^ nV i
                                let JH : G.obj.IdealSheafData := ∏ aa ∈ sH, (((qE aa).ker).comap G.toFirst) ^ nH aa
                                let qV : G.obj ⟶ Zb := G.toFirst ≫ c
                                let fY : G.obj ⟶ Y := qV ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
                                let Dline : G.obj.Modules := (Scheme.Modules.pullback fY).obj D₀
                                let Vline : G.obj.Modules := (Scheme.Modules.pullback qV).obj JV.sheaf
                                let Ltrue : G.obj.Modules := TauCeti.SheafOfModules.tensorProduct G.obj.sheaf Dline
                                  (TauCeti.SheafOfModules.tensorProduct G.obj.sheaf JH.sheaf Vline)
                                let N₀ := (Scheme.Modules.pullback L.toTotal).obj Ltrue
                                let Isel : Zk.IdealSheafData := Istrict.comap a
                                let Jsel (i : ι) : Zk.IdealSheafData := (Inv i).comap a
                                let Mcentral : Zk.Modules := (Scheme.Modules.pullback a).obj N₀
                                let _ : Zk.Over (Spec (CommRingCat.of k)) := ⟨rZ⟩
                                let Vbase (i : ι) : Scheme.{u} := (Jv i).subscheme
                                let eV (i : ι) : Vbase i ⟶ X' := (Jv i).subschemeι
                                let JG (i : ι) := (Jv i).comap G.toFirst
                                let bV (i : ι) : (JG i).subscheme ⟶ Vbase i :=
                                  ((Jv i).comapIso G.toFirst).hom ≫ pullback.snd G.toFirst (eV i)
                                ∃ (vE : ∀ i, Vbase i ⟶ F), (∀ i, vE i ≫ fCut = eV i) ∧
                                  let fE (i : ι) : Vbase i ⟶ Spec K := vE i ≫ fBase
                                  let Bsel (i : ι) : Scheme.{u} := pullback (bV i ≫ fE i) (Spec.map α)
                                  let gB (i : ι) : Bsel i ⟶ (JG i).subscheme := pullback.fst (bV i ≫ fE i) (Spec.map α)
                                  let rB (i : ι) := pullback.snd (bV i ≫ fE i) (Spec.map α)
                                  let IB (i : ι) : (Bsel i).IdealSheafData := (Ipre).comap ((gB i ≫ (JG i).subschemeι) ≫ G.toFirst ≫ c)
                                  let Mlocal (i : ι) : (Bsel i).Modules := (Scheme.Modules.pullback (gB i)).obj ((Scheme.Modules.pullback (JG i).subschemeι).obj Ltrue)
                                  let Esel (i : ι) : Scheme.{u} := pullback (fE i) (Spec.map α)
                                  let eSel (i : ι) : Esel i ⟶ Vbase i := pullback.fst (fE i) (Spec.map α)
                                  let rS (i : ι) := pullback.snd (fE i) (Spec.map α)
                                  let Ei (i : ι) : Scheme.{u} := pullback y (p i)
                                  let Eabs (i : ι) : Ei i ⟶ Zb := pullback.fst y (p i) ≫ m₀
                                  let PP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
                                  let PPlane : Scheme.{u} := Proj PP
                                  let Hsel (i : ι) : (Bsel i).IdealSheafData := (JH.comap (JG i).subschemeι).comap (gB i)
                                  let coords (i : ι) : Marks i → k × k := fun mm => (dir ⟨i,mm⟩ 0,dir ⟨i,mm⟩ 1)
                                  (∀ i, IsIntegral (Esel i) ∧
                                    (((J.comap (eV i)).comap (eSel i)).support.compl : Set ↥(Esel i)).Nonempty ∧ IsIntegral (Bsel i)) ∧
                                  ∃ (bSel : ∀ i, Bsel i ⟶ Esel i) (lE : ∀ i, Vbase i ⟶ Ei i) (eP : ∀ i, Ei i ≅ PPlane),
                                    (∀ i, IsPullback (gB i) (bSel i) (bV i) (eSel i) ∧
                                      BiranII.OriginalFirstPlaneCoordinateWitness.OriginalFirstPlaneCoordinates
                                        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                                        (hI := hI) (avoid := avoid) (owns := owns) i (coord i) (hKer i) (eP i)) ∧
                                    let w (i : ι) := (eSel i ≫ lE i) ≫ (eP i).hom
                                    let β (i : ι) := nativeActualSelectedBetaDimension k (rB i) (bSel i) (w i) (Hsel i) (nV i)
                                    (∀ i, NativeCanonicalGammaJetComparison k (rB i) (Mlocal i) (FOwn i) (coords i) (hWeight i) (nV i)) ∧
                                    let γ (i : ι) :=
                                      let _ : (Bsel i).Over (Spec (CommRingCat.of k)) := ⟨rB i⟩
                                      Module.finrank k (Cohomology (Mlocal i) 1)
                                    let cTrue (i : ι) : ℤ :=
                                      (BiranII.jetLength (fun mm : FOwn i => hWeight i mm.val) : ℤ) -
                                        BiranII.tri (nV i) + β i - γ i
                                    (∀ i, Module.finrank k (LinearMap.ker (nativeCentralVerticalMap k Isel Jsel Mcentral i)) =
                                        β i ∧
                                      β i = Module.finrank k (LinearMap.ker
                                        (atSites (fun a : FOwn i => hWeight i a.val) (fun a : FOwn i => P₀ i a.val) (nV i))) ∧
                                      γ i = Module.finrank k (Targets k (fun a : FOwn i => hWeight i a.val) ⧸
                                        LinearMap.range (atSites (fun a : FOwn i => hWeight i a.val)
                                          (fun a : FOwn i => P₀ i a.val) (nV i+1))) ∧
                                      (codim (range (selectedMovedTrace FOwn hWeight P₀ nV i)) : ℤ) = cTrue i) ∧
                                    bestCorner HOld cTrue Finset.univ ∅
                                      ((Module.finrank k Γ(Mcentral,⊤) : ℤ) - ∑ i, (β i : ℤ))

end
end AuditBiranIIOriginalPhysicalSelectedFamilyFixedGeometricCornerLiteral
