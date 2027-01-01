import EPIPaperICriticalOriginalProperRelativeWeightedNativeClosedFrameFactor
import EPIPaperICriticalOriginalProperRelativeWeightedClosedCoefficient
import EPIPaperICriticalActualRelativeReesSecondProjectiveFrame

/-! Read the base-side structure scalar on the whole true closed
weighted subscheme of the original proper full-DVR π. It is the same
given homogeneous numerator dehomogenized and evaluated on the original
closed-to-left factor. No field-only twist or mod-t² replacement. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry BigOperators

namespace EPIPaperI.CriticalOriginalProperRelativeWeightedClosedHomogeneousScalar
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualRelativeAffineReesGlobalSections
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedLeftCartesian
open EPIPaperI.CriticalOriginalProperRelativeWeightedNativeClosedFrameMate
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedCoefficient
open EPIPaperI.CriticalActualRelativeReesSecondProjectiveFrame

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem original_closed_X0_factor_preimage_top (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) :
    (original_weighted_closed_factors_to_X0 p hp n) ⁻¹ᵁ
      ((XZeroOpen (Base k)).ι ⁻¹ᵁ XZeroOpen (Base k)) = ⊤ := by
  let U := XZeroOpen (Base k)
  have hu : U.ι ⁻¹ᵁ U = ⊤ :=
    (congrArg (fun V : (Proj (planeGrading (Base k))).Opens => U.ι ⁻¹ᵁ V)
      (Scheme.Opens.opensRange_ι U)).symm.trans U.ι.preimage_opensRange
  rw [hu, Scheme.Hom.preimage_top]

def actual_original_closed_homogeneous_scalar (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ)
    {D : ℕ} (H : planeGrading (Base k) D) :
    Γ((actualWeightedOnProperRelative p hp n).subscheme, ⊤) :=
  (original_weighted_closed_factors_to_X0 p hp n).appLE
    ((XZeroOpen (Base k)).ι ⁻¹ᵁ XZeroOpen (Base k)) ⊤
    (original_closed_X0_factor_preimage_top p hp n).ge
    (((XZeroOpen (Base k)).ι.app (XZeroOpen (Base k))).hom (xZeroScalar (Base k) H))

theorem actual_original_closed_homogeneous_scalar_same_polynomial (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ)
    {D : ℕ} (H : planeGrading (Base k) D) :
    actual_original_closed_homogeneous_scalar p hp n H =
      (original_actual_weighted_closed_to_left p hp n).appTop
        (actualTopCoeff p (TauCeti.dehomogenize (R := Base k) (0 : Fin 3) H.val)) := by
  let U := XZeroOpen (Base k)
  let f := original_weighted_closed_factors_to_X0 p hp n
  let g := original_actual_weighted_closed_to_left p hp n
  let Z := (actualWeightedOnProperRelative p hp n).subscheme
  let r := g ≫ projection p
  let T := U.ι ⁻¹ᵁ U
  let htop : (⊤ : Z.Opens) ≤ f ⁻¹ᵁ T := (original_closed_X0_factor_preimage_top p hp n).ge
  have hX : (projectiveXZeroAffineIso (Base k)).hom ≫ U.ι = xZeroParameterization (Base k) :=
    projectiveXZeroAffineIso_hom_over_actual_plane (Base k)
  have hf : f ≫ U.ι = projectiveViaXZero r := by
    change ((g ≫ projection p) ≫ (projectiveXZeroAffineIso (Base k)).hom) ≫ U.ι =
      (g ≫ projection p) ≫ xZeroParameterization (Base k)
    rw [Category.assoc, hX]
  have hpre : (⊤ : Z.Opens) ≤ (f ≫ U.ι) ⁻¹ᵁ U := hf.symm ▸ top_le_projectiveViaXZero_preimage r
  have happ : U.ι.app U ≫ f.appLE T ⊤ htop =
      (f ≫ U.ι).appLE U ⊤ hpre := by
    rw [U.ι.app_eq_appLE]
    exact Scheme.Hom.appLE_comp_appLE f U.ι U T ⊤ le_rfl htop
  have hc : U.ι.app U ≫ f.appLE T ⊤ htop =
      (projectiveViaXZero r).appLE U ⊤ (top_le_projectiveViaXZero_preimage r) :=
    happ.trans (Scheme.Hom.congr_appLE _ hf U ⊤ hpre (top_le_projectiveViaXZero_preimage r))
  refine (congrArg (fun t : Γ(Proj (planeGrading (Base k)), U) ⟶ Γ(Z, ⊤) =>
    t.hom (xZeroScalar (Base k) H)) hc).trans ?_
  refine (projectiveViaXZero_scalar_appLE r H).trans ?_
  let B := CommRingCat.of (Plane k)
  let b := (Scheme.ΓSpecIso B).inv
  have hρ : b ≫ (g ≫ projection p).appTop =
      (b ≫ (projection p).appTop) ≫ g.appTop := by
    rw [Scheme.Hom.comp_appTop, Category.assoc]
  exact congrArg (fun t : B ⟶ Γ(Z, ⊤) =>
    t.hom (TauCeti.dehomogenize (R := Base k) (0 : Fin 3) H.val)) hρ

theorem actual_original_closed_homogeneous_scalar_zero_iff_mark_product (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ)
    {D : ℕ} (H : planeGrading (Base k) D) :
    actual_original_closed_homogeneous_scalar p hp n H = 0 ↔
      TauCeti.dehomogenize (R := Base k) (0 : Fin 3) H.val ∈ ∏ j : Fin 10, (mark p j) ^ n j := by
  rw [actual_original_closed_homogeneous_scalar_same_polynomial]
  exact original_full_DVR_weighted_closed_left_polynomial_zero_iff p hp n _

end
end EPIPaperI.CriticalOriginalProperRelativeWeightedClosedHomogeneousScalar
