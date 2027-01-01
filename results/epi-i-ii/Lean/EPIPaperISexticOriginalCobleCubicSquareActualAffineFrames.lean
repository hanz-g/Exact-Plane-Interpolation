import EPIPaperISexticOriginalCobleCubicSquareOldNativeCommonFrame
import EPIPaperISexticOriginalCobleOldGammaTwiceExceptionalCutIdeal
import EPIActualAffineSquareFractionRefinement
import EPIActualNativeIdealSameFractionAffine

/-! Genuine local coefficients of the common F/C² frame are stable
under smaller actual affines and imply equality of the two native
module images, with the same original degree-six plane frame. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite
open Scheme.Modules EPI.ActualAffineSquareFractionRefinement EPI.ActualNativeIdealSameFraction
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev M := originalCobleOldHomogeneousPulledTwist K 6
private abbrev π := originalCobleGluedOldProjection K
private abbrev D (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i
private abbrev P (j : Fin 3) := originalCobleCubicSquarePlaneOpen K j

def originalCobleOldCubicSquareGoodAffine
    (i : Fin 10) (p : planeGrade K 3) (V : (Y K).affineOpens) : Prop :=
  ∃ (j : Fin 3) (hv : V.val ≤ (π K) ⁻¹ᵁ P K j) (w : Γ(Y K,V.val)),
    IsRegular ((originalCobleOldPulledCubicCoefficient K p j V.val hv)^2) ∧
    IsRegular w ∧ (D K i).ideal V = Ideal.span (Set.singleton w) ∧
    (originalCobleOldPulledCubicCoefficient K p j V.val hv)^2*w =
      originalCobleOldPulledSexticCoefficient K j V.val hv

theorem original_coble_old_cubic_square_good_affine_restrict
    (i : Fin 10) (p : planeGrade K 3) {U V : (Y K).affineOpens} (h : V.val ≤ U.val) :
    originalCobleOldCubicSquareGoodAffine K i p U → originalCobleOldCubicSquareGoodAffine K i p V := by
  rintro ⟨j,hU,w,hc,hw,hD,hF⟩
  let hV := h.trans hU
  let q := restrictRing h
  let c := originalCobleOldPulledCubicCoefficient K p j U.val hU
  let c' := originalCobleOldPulledCubicCoefficient K p j V.val hV
  let f := originalCobleOldPulledSexticCoefficient K j U.val hU
  let f' := originalCobleOldPulledSexticCoefficient K j V.val hV
  have hCq : q c = c' := ConcreteCategory.congr_hom
    ((π K).appLE_map hU (homOfLE h).op) (originalCoblePlaneHomogeneousChartCoefficient K 3 p j)
  have hFq : q f = f' := ConcreteCategory.congr_hom ((π K).appLE_map hU (homOfLE h).op)
    (originalCoblePlaneHomogeneousChartCoefficient K 6 (originalCobleSexticDegreeSixNumerator K) j)
  have hSq : q (c^2) = (c')^2 :=
    (map_pow q c 2).trans (congrArg (fun z : Γ(Y K,V.val) => z^2) hCq)
  have hReg : IsRegular ((c')^2) :=
    (congrArg (fun z : Γ(Y K,V.val) => IsRegular z) hSq).mp
      (actual_regular_restrict_affine h hc)
  have hEq : (c')^2*q w = f' :=
    ((congrArg (fun z : Γ(Y K,V.val) => z*q w) hSq).symm.trans (map_mul q (c^2) w).symm).trans
      ((congrArg q hF).trans hFq)
  exact ⟨j,hV,q w,hReg,actual_regular_restrict_affine h hw,
    actual_affine_ideal_restrict_span h (D K i) w hD,hEq⟩

theorem original_coble_old_native_square_fraction_images_on_good_affine
    (i : Fin 10) (p : planeGrade K 3) (V : (Y K).affineOpens)
    (h : originalCobleOldCubicSquareGoodAffine K i p V) :
    let F : O (Y K) ⟶ M K := originalCobleOldSexticPulledArrow K
    let G : (D K i).sheaf ⟶ M K := (D K i).sheafι ≫ originalCobleOldCubicSquarePulledArrow K p
    Function.Injective (Scheme.Modules.Hom.app F V.val) ∧ Function.Injective (Scheme.Modules.Hom.app G V.val) ∧
      Set.range (Scheme.Modules.Hom.app F V.val) = Set.range (Scheme.Modules.Hom.app G V.val) := by
  obtain ⟨j,hV,w,hc,hw,hD,hEq⟩ := h
  let v := originalCobleOldHomogeneousPulledChartFrameSection K 6 j V.val hV
  let c := originalCobleOldPulledCubicCoefficient K p j V.val hV
  let f := originalCobleOldPulledSexticCoefficient K j V.val hV
  obtain ⟨hBasis,hF,hC⟩ :=
    original_coble_old_cubic_square_and_sextic_native_same_frame K p j V.val hV
  have hF' : Scheme.Modules.Hom.app (X := Y K) (originalCobleOldSexticPulledArrow K) V.val (1 : Γ(Y K,V.val)) = (c^2*w) • v :=
    hF.trans (congrArg (fun a : Γ(Y K,V.val) => a • v) hEq.symm)
  exact same_fraction_affine_native_images (D K i) (originalCobleOldSexticPulledArrow K)
    (originalCobleOldCubicSquarePulledArrow K p) V (c^2) w v hBasis.injective hc hw hD hF' hC

end EPIPaperISexticProj.E0AlgebraicSpecialization
