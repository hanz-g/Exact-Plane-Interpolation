import BiranIIOriginalPhysicalSelectedFamilyProperFlatFromAffineMarks

/-! The one true common principal base, original second center, actual chosen
own affines and their coefficient-wise regularity, all chosen jointly. -/
namespace BiranII.OriginalPhysicalFamilyOwnChartFields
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


variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))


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

local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (owns := owns))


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
open BiranII.OriginalSecondRelativeReesPhysicalCut
open BiranII.OriginalSecondPhysicalFamilyProper BiranII.OriginalSecondPhysicalFamilyFlat
theorem actual_original_physical_family_own_chart_fields
    {R : Type u} [CommRing R] [Algebra k R] [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (dir : (Σ i, Marks i) → Fin 2 → k) :
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let X' : Scheme.{u} := pullback pX E.ι
    ∀ V' : (Σ i, Marks i) → X'.affineOpens,
    let C : CommRingCat.{u} := Γ(E.toScheme,⊤)
    let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
    let qE : (Σ i, Marks i) → (E.toScheme ⟶ X') := markOn t r M E
    let pE : X' ⟶ E.toScheme := pullback.snd pX E.ι
    let JC : Ideal C := Ideal.span ({uE t} : Set C)
    let K : CommRingCat.{u} := CommRingCat.of (C ⧸ JC)
    let jC : C ⟶ K := ConcreteCategory.ofHom (C := CommRingCat) (X := C) (Y := K)
      (Ideal.Quotient.mk JC)
    let sZero : Spec K ⟶ E.toScheme := Spec.map jC ≫ E.toScheme.isoSpec.inv
    let c := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
    let m₀ := pullback.fst Pu (parameterZero (k := k))
    let y := originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
      (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
    let B (aa : Σ i, Marks i) := Γ(X',(V' aa).val)
    let axis (aa : Σ i, Marks i) (j : Fin 2) : C := uE (algebraMap k R (dir aa j))
    let J2 (aa : Σ i, Marks i) : Ideal (B aa) := originalFirstPhysicalSecondAffineIdeal
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M E (V' aa)
    let cV (aa : Σ i, Marks i) : C ⟶ B aa := originalSecondOwnAffineBaseCoeff
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t E (V' aa)
    let Jv (i : ι) : X'.IdealSheafData := ((pullback.fst y (p i) ≫ m₀).ker).comap c
    let fCut := pullback.fst pE sZero
    ∀ (hOwn : ∀ aa,(⊤ : E.toScheme.Opens) ≤ (qE aa) ⁻¹ᵁ (V' aa).val)
      (_hEach : ∀ aa : Σ i, Marks i,
        let ev : CommRingCat.of (MvPolynomial (Fin 2) C) ⟶ C := secondOwnGraphEvaluation C (axis aa)
        (∃ φ : MvPolynomial (Fin 2) C →+* B aa,
          IsPullback (Spec.map ((qE aa).appLE (V' aa).val ⊤ (hOwn aa))) (Spec.map (𝟙 C))
            (Spec.map (CommRingCat.ofHom φ)) (Spec.map ev) ∧
          J2 aa = (RingHom.ker ev.hom).map φ ∧
          φ.comp (MvPolynomial.C : C →+* MvPolynomial (Fin 2) C) = (cV aa).hom ∧ φ.Etale ∧ φ.Flat) ∧
        (∀ n : ℕ, IsLeftRegular (Ideal.Quotient.mk (J2 aa ^ n) ((cV aa).hom (uE t)))) ∧
        fCut.ker.comap (V' aa).val.ι = (Jv aa.1).comap (V' aa).val.ι),
    (∀ aa : Σ i, Marks i, ∃ φ : MvPolynomial (Fin 2) C →+* B aa,
      J2 aa = (RingHom.ker (MvPolynomial.eval (axis aa))).map φ ∧
      φ.comp (MvPolynomial.C : C →+* MvPolynomial (Fin 2) C) = (cV aa).hom ∧ φ.Flat) ∧
    (∀ (aa : Σ i, Marks i) (n : ℕ), IsLeftRegular (Ideal.Quotient.mk (J2 aa ^ n) ((cV aa).hom (uE t)))) ∧
    (∀ aa : Σ i, Marks i,
      fCut.ker.comap (V' aa).val.ι = (Jv aa.1).comap (V' aa).val.ι) := by
  intro S X₀ pX X' V' C uE qE pE JC K jC sZero c m₀ y B axis J2 cV Jv fCut hOwn hEach
  refine ⟨?_,?_,?_⟩
  · intro aa
    obtain ⟨φ,_hCart,hJ,hC,_hEt,hF⟩ := (hEach aa).1
    exact ⟨φ,hJ,hC,hF⟩
  · exact fun aa n => (hEach aa).2.1 n
  · exact fun aa => (hEach aa).2.2

end
end BiranII.OriginalPhysicalFamilyOwnChartFields
