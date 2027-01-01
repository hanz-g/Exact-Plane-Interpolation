import EPIPaperIActualOriginalTenCenterX0PowerTransport
import EPIPaperIActualOriginalTenCenterX0FromSpecBridge
import EPIPaperICobleSecondNativeReesSectionGradedMap
import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf

/-! The actual global blowup of the original P² at an arbitrary finite
roster in the fixed X₀ affine chart. Read its affine ideal in the
already checked original polynomial coordinates; then use the genuine
graded Rees maps and official global blowup chart. The actual
parameterization, center and coefficient maps are kept. -/
namespace BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open AlgebraicGeometry CategoryTheory
open EPIOneMarkedRees BiranII
open EPI.MarkedCenter
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.PowerTransport
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.NativeFromSpecBridge
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem exact_original_single_mark_ideal_map (a b : k) :
    ((originalPointX₀ a b).ker.ideal (nativeX₀AffineOpen k)).map
      (nativeX₀Coefficients k).toRingHom = markedIdeal (a,b) := by
  have h := original_weighted_center_map (fun _ : Fin 10 => a) (fun _ : Fin 10 => b)
    (fun _ : Fin 10 => 1)
  simpa only [pow_one,iInf_const,EPI.PolynomialJet.intersection] using h

variable {ι : Type w} [Finite ι]

def originalFiniteProjectiveCenter (p : ι → k × k) : (originalPlane k).IdealSheafData :=
  ⨅ j, (originalPointX₀ (p j).1 (p j).2).ker

theorem actual_original_finite_projective_center_affine_ideal_map (p : ι → k × k) :
    ((originalFiniteProjectiveCenter p).ideal (nativeX₀AffineOpen k)).map
      (nativeX₀Coefficients k).toRingHom = center p := by
  let e := nativeX₀Coefficients k
  let M : ι → Ideal (Poly₂ k) := fun j => markedIdeal (p j)
  let F : ι → (originalPlane k).IdealSheafData :=
    fun j => (originalPointX₀ (p j).1 (p j).2).ker
  have hF (j : ι) : (F j).ideal (nativeX₀AffineOpen k) = (M j).comap e.toRingHom := by
    have hMap : ((F j).ideal (nativeX₀AffineOpen k)).map e.toRingHom = M j :=
      exact_original_single_mark_ideal_map (p j).1 (p j).2
    exact (Ideal.comap_map_of_bijective _ e.bijective).symm.trans
      (congrArg (Ideal.comap e.toRingHom) hMap)
  change ((iInf F).ideal (nativeX₀AffineOpen k)).map e.toRingHom = iInf M
  rw [Scheme.IdealSheafData.ideal_iInf F,iInf_apply]
  rw [congrArg (fun G : ι → Ideal Γ(originalPlane k, (nativeX₀AffineOpen k).1) => iInf G)
    (funext hF)]
  exact Ideal.map_iInf_comap_of_surjective _ e.surjective M

private abbrev J (p : ι → k × k) := (originalFiniteProjectiveCenter p).ideal (nativeX₀AffineOpen k)
private abbrev M (p : ι → k × k) := center p

private theorem reverse_center_ideal_map (p : ι → k × k) :
    (M p).map (nativeX₀Coefficients k).symm.toRingHom = J p := by
  have h := actual_original_finite_projective_center_affine_ideal_map p
  exact (congrArg (fun N : Ideal (Poly₂ k) => N.map (nativeX₀Coefficients k).symm.toRingHom) h).symm.trans
    (Ideal.map_of_equiv (nativeX₀Coefficients k))

def finiteProjectiveReesForward (p : ι → k × k) :
    reesAlgebra.grade (J p) →+*ᵍ reesAlgebra.grade (M p) :=
  nativeReesSectionGradedMap (nativeX₀Coefficients k).toRingHom (actual_original_finite_projective_center_affine_ideal_map p).le

def finiteProjectiveReesBackward (p : ι → k × k) :
    reesAlgebra.grade (M p) →+*ᵍ reesAlgebra.grade (J p) :=
  nativeReesSectionGradedMap (nativeX₀Coefficients k).symm.toRingHom (reverse_center_ideal_map p).le

private theorem forward_coeff (p : ι → k × k) (x : reesAlgebra (J p)) (q : ℕ) :
    (finiteProjectiveReesForward p x).val.coeff q = (nativeX₀Coefficients k) (x.val.coeff q) :=
  Polynomial.coeff_map (nativeX₀Coefficients k).toRingHom q

private theorem backward_coeff (p : ι → k × k) (x : reesAlgebra (M p)) (q : ℕ) :
    (finiteProjectiveReesBackward p x).val.coeff q = (nativeX₀Coefficients k).symm (x.val.coeff q) :=
  Polynomial.coeff_map (nativeX₀Coefficients k).symm.toRingHom q

private theorem rees_left_inverse (p : ι → k × k) :
    Function.LeftInverse (finiteProjectiveReesBackward p) (finiteProjectiveReesForward p) := by
  intro x
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro q
  change (finiteProjectiveReesBackward p (finiteProjectiveReesForward p x)).val.coeff q = x.val.coeff q
  rw [backward_coeff,forward_coeff]
  exact (nativeX₀Coefficients k).symm_apply_apply _

private theorem rees_right_inverse (p : ι → k × k) :
    Function.RightInverse (finiteProjectiveReesBackward p) (finiteProjectiveReesForward p) := by
  intro x
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro q
  change (finiteProjectiveReesForward p (finiteProjectiveReesBackward p x)).val.coeff q = x.val.coeff q
  rw [forward_coeff,backward_coeff]
  exact (nativeX₀Coefficients k).apply_symm_apply _

def originalFiniteProjectiveReesProjIso (p : ι → k × k) :
    Proj (reesAlgebra.grade (M p)) ≅ Proj (reesAlgebra.grade (J p)) :=
  Proj.mapIso (finiteProjectiveReesForward p) (finiteProjectiveReesBackward p)
    (rees_right_inverse p) (rees_left_inverse p)

private theorem degreeZero_compare (p : ι → k × k) :
    (finiteProjectiveReesForward p).gradedZeroRingHom.comp
      (reesAlgebra.gradeZeroEquiv (J p)).toRingHom =
      (reesAlgebra.gradeZeroEquiv (M p)).toRingHom.comp (nativeX₀Coefficients k).toRingHom := by
  apply RingHom.ext
  intro r
  apply Subtype.ext
  apply Subtype.ext
  change Polynomial.map (nativeX₀Coefficients k).toRingHom ((reesAlgebra.gradeZeroEquiv (J p) r).val.val) =
    (reesAlgebra.gradeZeroEquiv (M p) ((nativeX₀Coefficients k) r)).val.val
  have hL := reesAlgebra.coe_gradeZeroEquiv (J p) r
  have hR := reesAlgebra.coe_gradeZeroEquiv (M p) ((nativeX₀Coefficients k) r)
  exact (congrArg (Polynomial.map (nativeX₀Coefficients k).toRingHom) hL).trans
    ((Polynomial.map_C (nativeX₀Coefficients k).toRingHom).trans hR.symm)

theorem actual_original_finite_projective_rees_proj_over_affine (p : ι → k × k) :
    (originalFiniteProjectiveReesProjIso p).hom ≫ BiranII.reesProjToBaseSpec (J p) =
      BiranII.reesProjToBaseSpec (M p) ≫ nativeSpecCoordinate k := by
  change (Proj.mapIso _ _ (rees_right_inverse p) (rees_left_inverse p)).hom ≫
    (Proj.toSpecZero (reesAlgebra.grade (J p)) ≫
      Spec.map (CommRingCat.ofHom (reesAlgebra.gradeZeroEquiv (J p)).toRingHom)) =
    (Proj.toSpecZero (reesAlgebra.grade (M p)) ≫
      Spec.map (CommRingCat.ofHom (reesAlgebra.gradeZeroEquiv (M p)).toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (nativeX₀Coefficients k).toRingHom)
  rw [← Category.assoc,Proj.mapIso_hom,Proj.map_toSpecZero]
  simp only [Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,degreeZero_compare p]

/-- Actual global blowup of the original projective scheme; this is
the official ideal-sheaf blowup, not a model affine blowup. -/
def originalFiniteProjectiveFirstAffineArrow (p : ι → k × k) :
    Proj (reesAlgebra.grade (center p)) ⟶ (originalFiniteProjectiveCenter p).blowup :=
  (originalFiniteProjectiveReesProjIso p).hom ≫
    (originalFiniteProjectiveCenter p).blowupChart (nativeX₀AffineOpen k).property

theorem actual_original_finite_projective_first_affine_arrow_open (p : ι → k × k) :
    IsOpenImmersion (originalFiniteProjectiveFirstAffineArrow p) := by
  let a := (originalFiniteProjectiveReesProjIso p).hom
  let b := (originalFiniteProjectiveCenter p).blowupChart (nativeX₀AffineOpen k).property
  have hA : IsOpenImmersion a := by
    change IsOpenImmersion (originalFiniteProjectiveReesProjIso p).hom
    infer_instance
  have hB : IsOpenImmersion b :=
    MorphismProperty.of_isPullback
      ((originalFiniteProjectiveCenter p).isPullback_blowupChart (nativeX₀AffineOpen k).property)
      (inferInstance : IsOpenImmersion (nativeX₀AffineOpen k).val.ι)
  exact @IsOpenImmersion.comp _ _ _ a b hA hB

theorem actual_original_finite_projective_first_affine_arrow_over_plane (p : ι → k × k) :
    originalFiniteProjectiveFirstAffineArrow p ≫ (originalFiniteProjectiveCenter p).blowupToBase =
      BiranII.reesProjToBaseSpec (center p) ≫ parameterization k := by
  let a := (originalFiniteProjectiveReesProjIso p).hom
  let b := (originalFiniteProjectiveCenter p).blowupChart (nativeX₀AffineOpen k).property
  let f := (originalFiniteProjectiveCenter p).blowupToBase
  let j := (nativeX₀AffineOpen k).property.fromSpec
  let q := BiranII.reesProjToBaseSpec (J p)
  let g := BiranII.reesProjToBaseSpec (M p)
  have hB : b ≫ f = q ≫ j :=
    (originalFiniteProjectiveCenter p).blowupChart_blowupToBase (nativeX₀AffineOpen k).property
  have hA : a ≫ q = g ≫ nativeSpecCoordinate k :=
    actual_original_finite_projective_rees_proj_over_affine p
  change (a ≫ b) ≫ f = g ≫ parameterization k
  calc
    _ = a ≫ (b ≫ f) := Category.assoc _ _ _
    _ = a ≫ (q ≫ j) := congrArg (fun z => a ≫ z) hB
    _ = (a ≫ q) ≫ j := (Category.assoc _ _ _).symm
    _ = (g ≫ nativeSpecCoordinate k) ≫ j := congrArg (fun z => z ≫ j) hA
    _ = g ≫ (nativeSpecCoordinate k ≫ j) := Category.assoc _ _ _
    _ = _ := congrArg (fun z => g ≫ z) (nativeSpecCoordinate_fromSpec k)

end
end BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
