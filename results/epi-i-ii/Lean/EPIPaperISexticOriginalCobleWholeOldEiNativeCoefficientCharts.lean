import EPIPaperISexticOriginalCobleWholeOldEiActualLaurentArrows
import EPIActualAffineSpecReadRestrictionSquare

/-! Literal polynomial and Laurent coefficients of the two true whole
old marked exceptional fibre opens. These RingEquivs are defined by
the actual Spec arrows, and the restriction maps are exactly the
actual localization and reciprocal maps. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
open EPI.ActualBinaryPolynomialOpenLaurent EPI.ActualAffineOpenSpecRingRead
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev a (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) (b : Fin 2) :=
  originalCobleWholeOldEiPolynomialArrow K i C b
private abbrev U (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) (b : Fin 2) :=
  originalCobleWholeOldEiActualSeparatorPreimage K i C b
private abbrev V (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) := U K i C 0 ⊓ U K i C 1
private abbrev d (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) :=
  originalCobleWholeOldEiActualLaurentArrow K i C

local instance actualPolyArrowOpen (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) (b : Fin 2) :
    IsOpenImmersion (a K i C b) := original_coble_whole_old_Ei_polynomial_arrow_isOpenImmersion K i C b
local instance actualLaurentArrowOpen (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) :
    IsOpenImmersion (d K i C) := original_coble_whole_old_Ei_actual_Laurent_arrow_openImmersion K i C

private theorem Hr (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) (b : Fin 2) :
    (a K i C b).opensRange = U K i C b :=
  original_coble_whole_old_Ei_polynomial_arrow_range_is_actual_separator_preimage K i C b

private theorem Hd (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) :
    (d K i C).opensRange = V K i C :=
  original_coble_whole_old_Ei_actual_Laurent_range K i C

private theorem ht {A X : Scheme.{u}} (l : A ⟶ X) [IsOpenImmersion l]
    (V : X.Opens) (h : l.opensRange = V) : (⊤ : A.Opens) ≤ l ⁻¹ᵁ V :=
  ((congrArg (fun W : X.Opens => l ⁻¹ᵁ W) h).symm.trans l.preimage_opensRange).ge

def originalCobleWholeOldEiNativePolynomialRead
    (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) (b : Fin 2) :
    Γ(E K i,U K i C b) ≃+* Polynomial K :=
  actualAffineOpenSpecRead (a K i C b) (U K i C b) (Hr K i C b)
    (ht (a K i C b) _ (Hr K i C b))

def originalCobleWholeOldEiNativeLaurentRead
    (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) :
    Γ(E K i,V K i C) ≃+* standardBinaryLaurentRing K :=
  actualAffineOpenSpecRead (d K i C) (V K i C) (Hd K i C)
    (ht (d K i C) _ (Hd K i C))

theorem original_coble_whole_old_Ei_native_Laurent_read_apply
    (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) (c : Γ(E K i,V K i C))
    (h : (⊤ : (Spec (T K)).Opens) ≤ (d K i C) ⁻¹ᵁ V K i C) :
    originalCobleWholeOldEiNativeLaurentRead K i C c =
      (Scheme.ΓSpecIso (T K)).hom ((d K i C).appLE (V K i C) ⊤ h c) :=
  actual_affine_open_Spec_read_apply (d K i C) (V K i C) (Hd K i C) h c

theorem original_coble_whole_old_Ei_native_left_restriction
    (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) (c : Γ(E K i,U K i C 0)) :
    originalCobleWholeOldEiNativeLaurentRead K i C
        ((E K i).presheaf.map (homOfLE (inf_le_left : V K i C ≤ U K i C 0)).op c) =
      algebraMap (Polynomial K) (standardBinaryLaurentRing K)
        (originalCobleWholeOldEiNativePolynomialRead K i C 0 c) := by
  exact actual_affine_Spec_read_restrict_of_cartesian_arrows (a K i C 0) (d K i C)
    (U K i C 0) (V K i C) inf_le_left (Hr K i C 0) (Hd K i C)
    (ht _ _ (Hr K i C 0)) (ht _ _ (Hd K i C))
    (CommRingCat.ofHom (algebraMap (Polynomial K) (standardBinaryLaurentRing K))) rfl c

theorem original_coble_whole_old_Ei_native_right_restriction
    (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) (c : Γ(E K i,U K i C 1)) :
    originalCobleWholeOldEiNativeLaurentRead K i C
        ((E K i).presheaf.map (homOfLE (inf_le_right : V K i C ≤ U K i C 1)).op c) =
      standardBinaryLaurentReverse K (originalCobleWholeOldEiNativePolynomialRead K i C 1 c) := by
  exact actual_affine_Spec_read_restrict_of_cartesian_arrows (a K i C 1) (d K i C)
    (U K i C 1) (V K i C) inf_le_right (Hr K i C 1) (Hd K i C)
    (ht _ _ (Hr K i C 1)) (ht _ _ (Hd K i C))
    (CommRingCat.ofHom (standardBinaryLaurentReverse K))
    (original_coble_whole_old_Ei_actual_Laurent_arrow_eq_reciprocal K i C).symm c

end EPIPaperISexticProj.E0AlgebraicSpecialization
