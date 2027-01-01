import EPIPaperICriticalOriginalRelativeActualThickLaurentReesArrows
import EPIPaperICriticalOriginalRelativeActualReesRatioReciprocal

/-! Read actual affine scheme maps back to their rings, and compare the original cut
coefficients and original ratio on the very same polynomial quotient chart. These are readbacks,
not the coordinate transition. -/
namespace EPIPaperI.CriticalOriginalRelativeThickLaurentAffineReadback
open AlgebraicGeometry CategoryTheory MvPolynomial
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalRelativeReesModelToCut
open EPIPaperI.CriticalActualRelativeSeparatorWeightedContraction
open EPIPaperI.CriticalOriginalRelativeActualThickCutQuotient
open EPIPaperI.CriticalOriginalRelativeThickCutQuotientKernel
open EPIPaperI.CriticalOriginalRelativeActualThickCutScheme
open EPIPaperI.CriticalOriginalRelativeActualThickLaurentScheme
open EPIPaperI.CriticalOriginalRelativeActualThickLaurentReesArrows
open EPIPaperI.CriticalOriginalRelativeActualReesRatioReciprocal
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

abbrev originalAffineReadback {B A : CommRingCat.{u}} (j : Spec A ⟶ Spec B) : B ⟶ A :=
  originalSpecTopReadback j ≫ (Scheme.ΓSpecIso A).hom

theorem original_affine_readback_factor {B C A : CommRingCat.{u}}
    (f : B ⟶ C) (g : Spec A ⟶ Spec C) :
    originalAffineReadback (g ≫ Spec.map f) = f ≫ originalAffineReadback g := by
  change originalSpecTopReadback (g ≫ Spec.map f) ≫ (Scheme.ΓSpecIso A).hom =
    f ≫ (originalSpecTopReadback g ≫ (Scheme.ΓSpecIso A).hom)
  rw [original_spec_top_readback_factor f g (g ≫ Spec.map f) rfl, Category.assoc]

theorem original_affine_readback_Spec_map {B A : CommRingCat.{u}} (f : B ⟶ A) :
    originalAffineReadback (Spec.map f) = f := by
  change ((Scheme.ΓSpecIso B).inv ≫ (Spec.map f).appTop) ≫ (Scheme.ΓSpecIso A).hom = f
  rw [← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem original_affine_readback_cut_ratio (p : Marks k) (hp : Function.Injective (centralMarks p))
    (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) {A : CommRingCat.{u}}
    (j : Spec A ⟶ Spec (originalThickCutPolynomialRing k (n i))) :
    (originalAffineReadback
      ((j ≫ Spec.map (originalThickLaurentCutCoefficient p hp n i a)) ≫
        Spec.map (CommRingCat.ofHom (cutMap p i a)))).hom (ratio p i a (other a)) =
    (originalAffineReadback j).hom (thickRatioClass k (n i)) := by
  rw [original_affine_readback_factor, original_affine_readback_factor]
  let e := actualRelativeThickCutToPolynomialQuotient p hp i a n
  let z := cutMap p i a (ratio p i a (other a))
  change (originalAffineReadback j).hom (e (Ideal.Quotient.mk (originalActualThickCutIdeal p i a n) z)) =
    (originalAffineReadback j).hom (thickRatioClass k (n i))
  exact congrArg (originalAffineReadback j).hom (actualRelativeThickCutToPolynomialQuotient_ratio p hp i a n)

theorem original_affine_readback_cut_base (p : Marks k) (hp : Function.Injective (centralMarks p))
    (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) {A : CommRingCat.{u}}
    (j : Spec A ⟶ Spec (originalThickCutPolynomialRing k (n i))) (F : Plane k) :
    (originalAffineReadback
      ((j ≫ Spec.map (originalThickLaurentCutCoefficient p hp n i a)) ≫
        Spec.map (CommRingCat.ofHom (cutCoeff p i a)))).hom F =
    (originalAffineReadback j).hom
      (Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) (modelBasePoly p i a F)) := by
  rw [original_affine_readback_factor, original_affine_readback_factor]
  let e := actualRelativeThickCutToPolynomialQuotient p hp i a n
  change (originalAffineReadback j).hom
      (e (Ideal.Quotient.mk (originalActualThickCutIdeal p i a n) (cutCoeff p i a F))) = _
  exact congrArg (originalAffineReadback j).hom (actualRelativeThickCutToPolynomialQuotient_base p hp i a n F)

end
end EPIPaperI.CriticalOriginalRelativeThickLaurentAffineReadback
