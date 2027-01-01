import BiranIIOriginalPhysicalSelectedQuadraticRatioRosterVerticalLabels
import BiranIIOriginalFirstPhysicalSelectedVerticalChart
import BiranIIOriginalFirstPhysicalSecondSelectedAffineEtale
import BiranIIOriginalPrincipalChartPhiEtale
import BiranIIOriginalPhysicalSelectedRatioCommonPrincipal
import BiranIIOriginalSecondCenterOwnAffinesCover
import BiranIIOriginalFirstPhysicalSecondSelectedGraphTauRegular

/-! The one true common principal base, original second center, actual chosen
own affines and their coefficient-wise regularity, all chosen jointly. -/
namespace BiranII.OriginalPhysicalQuadraticCommonPrincipalEtaleVerticalSecondReesInput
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

variable {k R : Type u} [Field k] [CommRing R] {Y : Scheme.{u}}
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

variable [Algebra k R]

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
open BiranII.OriginalPhysicalSelectedQuadraticRatioRosterVerticalLabels BiranII.OriginalFirstPhysicalSelectedVerticalChart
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

theorem actual_original_quadratic_second_center_etale_vertical_rees_input_on_same_principal_roster
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t =
      BiranII.OriginalPointedCoordinateGraph.parameterZero (k := k))
    (D : (physicalSecondReesBase R).Opens) (hGood : D ≤ good t r M h0)
    (hs : Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k) ∈ D)
    (coord : ∀ i, AxisPolynomial k →ₐ[k] A i)
    (d : ∀ a : Σ i, Marks i, A a.1)
    (_ha : ∀ i (j : Fin 2), Polynomial.C (coord i (MvPolynomial.X j)) ∈ Jb i)
    [hAlg : ∀ a : Σ i, Marks i, Algebra (AxisPolynomial k) (Localization.Away (d a))]
    (_hD : ∀ a : Σ i, Marks i,
      algebraMap (AxisPolynomial k) (Localization.Away (d a)) =
        (algebraMap (A a.1) (Localization.Away (d a))).comp (coord a.1).toRingHom)
    (_hJloc : ∀ a : Σ i, Marks i,
      (Jb a.1).map (Polynomial.mapRingHom (algebraMap (A a.1) (Localization.Away (d a)))) =
        BiranII.OriginalNativeTauTensorEquiv.nativePrunedTauLocalizedCentre (k := k) (d a))
    [hCoord : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom))]
    (_hu : ∀ a : Σ i, Marks i, IsUnit ((M a.1 a.2).graph (Polynomial.C (d a))))
    (dir drift : (Σ i, Marks i) → Fin 2 → k)
    (_hAxes : ∀ (a : Σ i, Marks i) (j : Fin 2),
      (M a.1 a.2).graph (Polynomial.C (coord a.1 (MvPolynomial.X j))) =
        (M a.1 a.2).graph Polynomial.X * (algebraMap k R (dir a j) + t * algebraMap k R (drift a j))) :
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    ∃ δ : R,
      let E : (physicalSecondReesBase R).Opens := PrimeSpectrum.basicOpen δ
      let inc : E.toScheme ⟶ S := E.ι
      let X' : Scheme.{u} := pullback pX inc
      ∃ _hED : E ≤ D, r δ ≠ 0 ∧
        ∃ hAff : IsAffineOpen E,
          let _ : IsAffine E.toScheme := hAff
          ∃ V' : (Σ i, Marks i) → X'.affineOpens,
            let C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
            let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
            let J : X'.IdealSheafData := Jcenter t r M E
            let Off : X'.Opens := ⟨(J.support : Set ↥X')ᶜ, J.support.isClosed.isOpen_compl⟩
            let qE : (Σ i, Marks i) → (E.toScheme ⟶ X') := markOn t r M E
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
              ∀ a : Σ i, Marks i,
                let B : CommRingCat.{u} := Γ(X', (V' a).val)
                let axis : Fin 2 → C := fun b => uE (algebraMap k R (dir a b))
                let ev : CommRingCat.of (MvPolynomial (Fin 2) C) ⟶ C :=
                  secondOwnGraphEvaluation C axis
                let J2 : Ideal B := originalFirstPhysicalSecondAffineIdeal (π := π)
                  (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                  (hI := hI) (avoid := avoid) (owns := owns) t r M E (V' a)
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
                  (((pullback.fst y (p a.1) ≫ m₀).ker).comap c).comap (V' a).val.ι := by
  intro S X₀ pX
  obtain ⟨T, j, sU, etaU, hOpen, hSelected, hSame, hBase, hFlat, hEta, hCut⟩ :=
    actual_selected_native_quadratic_ratio_translated_roster_keeps_vertical_labels
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M coord d _ha _hD _hJloc _hu dir drift _hAxes
  let _ : ∀ a : Σ i, Marks i, IsOpenImmersion (j a) := hOpen
  obtain ⟨δ, hED, hδ, hAff, V', hRange, hOwn, hForeign⟩ :=
    exists_original_selected_branch_actual_affines_on_same_principal_base
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 D hGood hs T j sU hSame
  let E : (physicalSecondReesBase R).Opens := PrimeSpectrum.basicOpen δ
  let _ : IsAffine E.toScheme := hAff
  have hCover := actual_original_second_center_own_affines_cover_and_offsupport_overlap
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V' hOwn hForeign
  refine ⟨δ, hED, hδ, hAff, V', hOwn, hForeign, hCover.1, hCover.2, ?_⟩
  let C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
  intro a B axis ev J2 cV
  refine ⟨?_,?_,?_⟩
  · obtain ⟨φ, hJ2, Hgraph, hCoeff, hBack⟩ :=
      actual_original_second_selected_graph_center_affine_readback
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E (V' a) a
        (hOwn a) (T a) (j a) (sU a) (etaU a) (dir a) (hRange a)
        (hSame a) (hSelected a) (hBase a) (hForeign a)
    have hE := actual_original_second_selected_affine_ratio_arrow_etale
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t E (V' a) (T a) (j a)
      (etaU a) (hRange a) (hEta a)
    let _ : Algebra (MvPolynomial (Fin 2) C) B := φ.toAlgebra
    have hEt : Algebra.Etale (MvPolynomial (Fin 2) C) B :=
      actual_principal_chart_phi_etale_from_original_ratio_readback (k := k) E t φ _ hBack hE
    have hEt' : φ.Etale := RingHom.etale_algebraMap.mpr hEt
    exact ⟨φ, Hgraph, hJ2, hCoeff, hEt', (RingHom.Etale.iff_flat_and_formallyUnramified.mp hEt').1⟩
  · exact actual_original_second_selected_graph_tau_regular_mod_all_powers
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E (V' a) a
      (hOwn a) (T a) (j a) (sU a) (etaU a) (dir a) (hRange a)
      (hSame a) (hSelected a) (hBase a) (hForeign a) (hFlat a)

  · exact actual_original_first_physical_selected_vertical_chart
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
      t E a.1 (j a) (V' a).val (hRange a) (hCut a)

end
end BiranII.OriginalPhysicalQuadraticCommonPrincipalEtaleVerticalSecondReesInput
