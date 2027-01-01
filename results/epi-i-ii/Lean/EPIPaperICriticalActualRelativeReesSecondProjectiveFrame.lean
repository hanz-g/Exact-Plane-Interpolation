import EPIPaperICriticalProjectiveX0WeightFrame
import EPIPaperICriticalActualRelativeReesSecondAmbientPolynomial

/-! The coefficient of a genuine homogeneous projective section in the
X₀^D frame pulled along the original affine Rees projection. Full DVR
and mod t² are kept separate; the latter is on the actual pullback. -/
namespace EPIPaperI.CriticalActualRelativeReesSecondProjectiveFrame
open AlgebraicGeometry CategoryTheory MvPolynomial
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualMarkedCutSecondOrder
open EPIPaperI.CriticalActualRelativeReesSecondOpenChart
open EPIPaperI.CriticalActualRelativeReesSecondAmbientPolynomial
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable {k : Type u} [Field k]

def projectiveViaXZero {R : Type u} [CommRing R] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of (MvPolynomial (Fin 2) R))) :
    Y ⟶ Proj (planeGrading R) :=
  f ≫ xZeroParameterization R

theorem top_le_projectiveViaXZero_preimage {R : Type u} [CommRing R] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of (MvPolynomial (Fin 2) R))) :
    ⊤ ≤ (projectiveViaXZero f) ⁻¹ᵁ XZeroOpen R := by
  have he : (xZeroParameterization R) ⁻¹ᵁ XZeroOpen R = ⊤ :=
    le_antisymm le_top (top_le_xZeroParameterization_preimage R)
  rw [projectiveViaXZero, Scheme.Hom.comp_preimage, he, Scheme.Hom.preimage_top]

theorem projectiveViaXZero_scalar_appLE {R : Type u} [CommRing R] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of (MvPolynomial (Fin 2) R))) {D : ℕ}
    (H : planeGrading R D) :
    (projectiveViaXZero f).appLE (XZeroOpen R) ⊤ (top_le_projectiveViaXZero_preimage f)
      (xZeroScalar R H) =
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 2) R))).inv ≫ f.appTop)
        (TauCeti.dehomogenize (R := R) (0 : Fin 3) H.val) := by
  let g := xZeroParameterization R
  let U : (Proj (planeGrading R)).Opens := XZeroOpen R
  have htop : f.appLE ⊤ ⊤ le_top = f.appTop := f.appLE_eq_app
  have hcomp : g.appLE U ⊤ (top_le_xZeroParameterization_preimage R) ≫ f.appTop =
      (projectiveViaXZero f).appLE U ⊤ (top_le_projectiveViaXZero_preimage f) := by
    rw [← htop]
    exact Scheme.Hom.appLE_comp_appLE f g U ⊤ ⊤ (top_le_xZeroParameterization_preimage R) le_top
  have h := congrArg (fun a : Γ(Proj (planeGrading R), U) ⟶ Γ(Y, ⊤) ↦ a (xZeroScalar R H)) hcomp
  refine h.symm.trans ?_
  change f.appTop ((xZeroParameterization R).appLE (XZeroOpen R) ⊤
    (top_le_xZeroParameterization_preimage R) (xZeroScalar R H)) = _
  rw [xZeroParameterization_appLE_true_frame_coefficient]
  rfl

def originalSecondProjectiveFrameScalar (p : Marks k) {D : ℕ}
    (H : planeGrading (Base k) D) : Γ(OriginalReesSecond p, ⊤) :=
  let f := originalReesSecondToPlane p
  (projectiveViaXZero f).appLE (XZeroOpen (Base k)) ⊤ (top_le_projectiveViaXZero_preimage f)
    (xZeroScalar (Base k) H)

theorem original_second_projective_scalar_same_F (p : Marks k) {D : ℕ}
    (H : planeGrading (Base k) D) :
    originalSecondProjectiveFrameScalar p H =
      (originalSecondPolynomialSection p).hom
        (TauCeti.dehomogenize (R := Base k) (0 : Fin 3) H.val) :=
  projectiveViaXZero_scalar_appLE (originalReesSecondToPlane p) H

theorem original_full_DVR_projective_frame_same_F (p : Marks k) {D : ℕ}
    (H : planeGrading (Base k) D) :
    (projectiveViaXZero (projection p)).appLE (XZeroOpen (Base k)) ⊤
      (top_le_projectiveViaXZero_preimage (projection p)) (xZeroScalar (Base k) H) =
      ((Scheme.ΓSpecIso (CommRingCat.of (Plane k))).inv ≫ (projection p).appTop)
        (TauCeti.dehomogenize (R := Base k) (0 : Fin 3) H.val) :=
  projectiveViaXZero_scalar_appLE (projection p) H

theorem original_second_polynomial_same_homogeneous_reduction {D : ℕ}
    (H : planeGrading (Base k) D) :
    MvPolynomial.map (Ideal.Quotient.mk (baseSecondIdeal k))
      (TauCeti.dehomogenize (R := Base k) (0 : Fin 3) H.val) =
      TauCeti.dehomogenize (R := BaseSecond k) (0 : Fin 3)
        (MvPolynomial.map (Ideal.Quotient.mk (baseSecondIdeal k)) H.val) :=
  TauCeti.map_dehomogenize (Ideal.Quotient.mk (baseSecondIdeal k)) (0 : Fin 3) H.val

end
end EPIPaperI.CriticalActualRelativeReesSecondProjectiveFrame
