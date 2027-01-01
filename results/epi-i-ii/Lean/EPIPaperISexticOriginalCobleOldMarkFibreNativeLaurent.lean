import EPIPaperISexticOriginalCobleOldMarkFibrePolynomialCover
import EPIPaperISexticOriginalCobleOldSeparatorOverlapOpen
import EPIActualReesAffineSpecReciprocal
import EPIActualBinaryPolynomialOpenLaurent

/-! Both overlap restrictions of the actual old marked exceptional fibre
are the literal polynomial localization and its reciprocal chart. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace BiranII EPIOneMarkedRees
open EPI.CobleReesSeparatorCut EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]


open EPI.ActualReesAffineSpecReciprocal EPI.ActualBinaryPolynomialOpenLaurent

private abbrev J := OriginalCobleOldCoordinateCenter K
private abbrev E (i : Fin 10) := OldMarkedFibre₁ K i
private abbrev A := OldMarkedFibre₁_PolyChart K
private abbrev B := T K

variable {i : Fin 10} (C : ActualOldMarkedFibrePolynomialCover K i)

private abbrev sepRing (b : Fin 2) := CommRingCat.of (Cut (J K) (C.index b) C.sep)
private abbrev underlying (b : Fin 2) := CommRingCat.of (actualReesChart (J K) (C.index b))
private abbrev Q (b : Fin 2) : A K ⟶ Spec (sepRing K C b) :=
  Spec.map (CommRingCat.ofHom (C.q b))
private abbrev N (b : Fin 2) : Spec (sepRing K C b) ⟶ Spec (underlying K C b) :=
  Spec.map (CommRingCat.ofHom (includeChart (J K) (C.index b) C.sep))
private abbrev F (b : Fin 2) := originalCobleOldActualSeparatorLeftArrow K (C.index b) C.sep

local instance sepOpen (b : Fin 2) : IsOpenImmersion (F K C b) :=
  originalCobleOldActualSeparatorLeftArrow_openImmersion K (C.index b) C.sep
local instance markOpen (b : Fin 2) : IsOpenImmersion (C.arrow b) := C.open_immersion b

theorem original_old_marked_fibre_poly_overlap_basicOpen :
    (C.arrow 0) ⁻¹ᵁ (C.arrow 1).opensRange =
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K) := by
  let p := OldMarkedFibre₁_toLeft K i
  have hR : (C.arrow 1).opensRange = p ⁻¹ᵁ (F K C 1).opensRange :=
    actualCartesianOpensRange (C.cartesian 1)
  have hd : originalOldOtherNativeIndex (0 : Fin 2) = 1 := rfl
  calc
    _ = (C.arrow 0) ⁻¹ᵁ (p ⁻¹ᵁ (F K C 1).opensRange) :=
      congrArg (fun U : (E K i).Opens => (C.arrow 0) ⁻¹ᵁ U) hR
    _ = ((C.arrow 0) ≫ p) ⁻¹ᵁ (F K C 1).opensRange :=
      (Scheme.Hom.comp_preimage _ _ _).symm
    _ = ((Q K C 0) ≫ F K C 0) ⁻¹ᵁ (F K C 1).opensRange :=
      congrArg (fun g : A K ⟶ OriginalCobleOldLeftReesArm K => g ⁻¹ᵁ (F K C 1).opensRange)
        (C.cartesian 0).w
    _ = (Q K C 0) ⁻¹ᵁ ((F K C 0) ⁻¹ᵁ (F K C 1).opensRange) :=
      Scheme.Hom.comp_preimage _ _ _
    _ = (Q K C 0) ⁻¹ᵁ PrimeSpectrum.basicOpen (includeChart (J K) (C.index 0) C.sep
          (reesChartRatio (J K) (C.index 0) (C.index 1))) :=
      congrArg (fun U : (Spec (sepRing K C 0)).Opens => (Q K C 0) ⁻¹ᵁ U)
        (originalCobleOldActualSeparatorLeft_preimage_ratio K (C.index 0) (C.index 1) C.sep)
    _ = _ := by
      unfold Q
      rw [SpecMap_preimage_basicOpen]
      let v : Fin 2 → Polynomial K := fun b =>
        C.q 0 (includeChart (J K) (C.index 0) C.sep
          (reesChartRatio (J K) (C.index 0) (C.index b)))
      have hv : v 1 = (Polynomial.X : Polynomial K) :=
        (congrArg v hd).symm.trans (C.ratio 0)
      exact congrArg (fun f : Polynomial K => PrimeSpectrum.basicOpen f) hv

private def toUnderlying (b : Fin 2) (q : Spec (B K) ⟶ A K) :
    Spec (B K) ⟶ Spec (underlying K C b) := q ≫ Q K C b ≫ N K C b

private theorem toUnderlying_left (b : Fin 2) (q : Spec (B K) ⟶ A K) :
    toUnderlying K C b q ≫ originalCobleOldReesAffineToLeft K (C.index b) =
      (q ≫ C.arrow b) ≫ OldMarkedFibre₁_toLeft K i := by
  change (q ≫ Q K C b ≫ N K C b) ≫ originalCobleOldReesAffineToLeft K (C.index b) =
    (q ≫ C.arrow b) ≫ OldMarkedFibre₁_toLeft K i
  simp only [Category.assoc]
  exact congrArg (fun z => q ≫ z) (C.cartesian b).w.symm

private theorem toUnderlying_ratio (b : Fin 2) (q : Spec (B K) ⟶ A K) :
    (Spec.preimage (toUnderlying K C b q)).hom
      (reesChartRatio (J K) (C.index b) (C.index (originalOldOtherNativeIndex b))) =
    (Spec.preimage q).hom Polynomial.X := by
  unfold toUnderlying Q N
  simp only [Spec.preimage_comp, Spec.preimage_map]
  exact congrArg (Spec.preimage q).hom (C.ratio b)

theorem original_old_marked_fibre_poly_ratios_reciprocal (a b : Spec (B K) ⟶ A K)
    (h : a ≫ C.arrow 0 = b ≫ C.arrow 1) :
    (Spec.preimage a).hom Polynomial.X * (Spec.preimage b).hom Polynomial.X = 1 := by
  let l := toUnderlying K C 0 a
  let r := toUnderlying K C 1 b
  have hEq : l ≫ originalCobleOldReesAffineToLeft K (C.index 0) =
      r ≫ originalCobleOldReesAffineToLeft K (C.index 1) :=
    (toUnderlying_left K C 0 a).trans
      ((congrArg (fun z => z ≫ OldMarkedFibre₁_toLeft K i) h).trans
        (toUnderlying_left K C 1 b).symm)
  have hL := toUnderlying_ratio K C 0 a
  have hR := toUnderlying_ratio K C 1 b
  change (Spec.preimage l).hom (reesChartRatio (J K) (C.index 0) (C.index 1)) =
    (Spec.preimage a).hom Polynomial.X at hL
  change (Spec.preimage r).hom (reesChartRatio (J K) (C.index 1) (C.index 0)) =
    (Spec.preimage b).hom Polynomial.X at hR
  exact (congrArg₂ (·*·) hL hR).symm.trans
    (actual_rees_affine_spec_ratios_mul (J K) (C.index 0) (C.index 1) (B K) l r hEq)

theorem original_old_marked_fibre_both_native_Laurent_arrows :
    ∃ E : Spec (B K) ≅ pullback (C.arrow 0) (C.arrow 1),
      E.hom ≫ pullback.fst (C.arrow 0) (C.arrow 1) = EPI.ActualBinaryPolynomialOpenLaurent.L K ∧
      E.hom ≫ pullback.snd (C.arrow 0) (C.arrow 1) = EPI.ActualBinaryPolynomialOpenLaurent.R K :=
  actual_polynomial_open_overlap_both_Laurent_arrows K (C.arrow 0) (C.arrow 1) (OldMarkedFibre₁_toK K i)
    (C.projection 0) (C.projection 1) (original_old_marked_fibre_poly_overlap_basicOpen K C)
    (original_old_marked_fibre_poly_ratios_reciprocal K C)

end EPIPaperISexticProj.E0AlgebraicSpecialization
