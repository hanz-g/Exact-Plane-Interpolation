import EPIPaperISexticOriginalCobleWholeOldEiActualLaurentArrows

/-! The original whole-E_i polynomial and Laurent arrows retain the
actual separator coefficient map, after their actual transport to the
whole old closed fibre. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace BiranII EPIOneMarkedRees
open EPIPaperI.ActualPlaneChartZero EPI.CobleReesSeparatorCut
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
open EPI.ActualBinaryPolynomialOpenLaurent
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev J := OriginalCobleOldCoordinateCenter K
private abbrev p (i : Fin 10) := pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev j := originalCobleOldLeftEmbedding K
private abbrev H (i : Fin 10) := originalCobleOldExceptionalLeftFibreIso K i
private abbrev B (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) (b : Fin 2) :=
  CommRingCat.of (Cut (J K) (C.index b) C.sep)
private abbrev Q (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) (b : Fin 2) :
    Spec (P K) ⟶ Spec (B K i C b) :=
  Spec.map (CommRingCat.ofHom (C.q b))
private abbrev a (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) (b : Fin 2) :=
  originalCobleOldActualSeparatorLeftArrow K (C.index b) C.sep ≫ j K

theorem original_coble_whole_old_Ei_polynomial_arrow_over_actual_separator
    (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) (b : Fin 2) :
    originalCobleWholeOldEiPolynomialArrow K i C b ≫ p K i =
      Q K i C b ≫ a K i C b := by
  have hE : (H K i).hom ≫ p K i = OldMarkedFibre₁_toLeft K i ≫ j K :=
    (originalCobleOldExceptionalLeftFibreIso_over_both K i).1
  let g := originalCobleOldActualSeparatorLeftArrow K (C.index b) C.sep
  change (C.arrow b ≫ (H K i).hom) ≫ p K i = Q K i C b ≫ (g ≫ j K)
  calc
    _ = C.arrow b ≫ (OldMarkedFibre₁_toLeft K i ≫ j K) :=
      (Category.assoc _ _ _).trans (congrArg (fun f => C.arrow b ≫ f) hE)
    _ = (C.arrow b ≫ OldMarkedFibre₁_toLeft K i) ≫ j K := (Category.assoc _ _ _).symm
    _ = (Q K i C b ≫ g) ≫ j K := congrArg (fun f => f ≫ j K) (C.cartesian b).w
    _ = _ := Category.assoc _ _ _

theorem original_coble_whole_old_Ei_Laurent_over_actual_first_separator
    (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) :
    originalCobleWholeOldEiActualLaurentArrow K i C ≫ p K i =
      (L K ≫ Q K i C 0) ≫ a K i C 0 := by
  change (L K ≫ originalCobleWholeOldEiPolynomialArrow K i C 0) ≫ p K i = _
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun f => L K ≫ f)
      (original_coble_whole_old_Ei_polynomial_arrow_over_actual_separator K i C 0)).trans
      (Category.assoc _ _ _).symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
