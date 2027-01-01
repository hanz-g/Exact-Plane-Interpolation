import EPIPaperICriticalOriginalProperRelativeClosedFatPointQuotient
import EPIPaperICriticalOriginalRelativeThickLaurentAffineReadback

/-! Restrict the already verified global polynomial coefficient map of the
actual weighted closed scheme to each original polynomial-quotient cut.
The resulting coefficient is literally the calibrated modelBasePoly of
the original pair of shifted axes on that cut. -/
namespace EPIPaperI.CriticalOriginalRelativeClosedCoefficientOnPolynomialCut
open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalRelativeReesModelToCut
open EPIPaperI.CriticalActualRelativeSeparatorWeightedContraction
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperRelativeMarkedCutsAndRightCover
open EPIPaperI.CriticalActualRelativeAffineReesGlobalSections
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedLeftCartesian
open EPIPaperI.CriticalOriginalProperRelativeWeightedLeftHandoff
open EPIPaperI.CriticalOriginalProperRelativeClosedFatPointQuotient
open EPIPaperI.CriticalOriginalRelativeActualThickCutQuotient
open EPIPaperI.CriticalOriginalRelativeActualThickCutScheme
open EPIPaperI.CriticalOriginalRelativeThickPolynomialOverlap
open EPIPaperI.CriticalOriginalRelativeActualThickLaurentReesArrows
open EPIPaperI.CriticalOriginalRelativeActualReesRatioReciprocal
open EPIPaperI.CriticalOriginalRelativeThickLaurentAffineReadback
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

abbrev originalClosedPolynomialCutTopReadback (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    Γ((originalProperRelativeWeighted p hp n).subscheme, ⊤) ⟶ originalThickCutPolynomialRing k (n i) :=
  (originalClosedCutPolynomialArrow p hp n i a).appTop ≫
    (Scheme.ΓSpecIso (originalThickCutPolynomialRing k (n i))).hom

theorem original_closed_polynomial_cut_over_affine_Rees (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    originalClosedCutPolynomialArrow p hp n i a ≫ original_actual_weighted_closed_to_left p hp n =
      Spec.map (originalThickLaurentCutCoefficient p hp n i a) ≫ cutInclusion p i a := by
  let j := originalRelativeTwoOpenLeft p hp
  let _ : IsOpenImmersion j := original_proper_relative_left_isOpenImmersion p hp
  apply (cancel_mono j).mp
  change (originalClosedCutPolynomialArrow p hp n i a ≫ original_actual_weighted_closed_to_left p hp n) ≫
      originalRelativeTwoOpenLeft p hp =
    (Spec.map (originalThickLaurentCutCoefficient p hp n i a) ≫ cutInclusion p i a) ≫
      originalRelativeTwoOpenLeft p hp
  simp only [Category.assoc, original_actual_weighted_closed_to_left_comp]
  exact original_closed_polynomial_cut_over_proper p hp n i a

theorem original_closed_polynomial_cut_readback_same_affine_coefficient (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) (F : Plane k) :
    (originalClosedPolynomialCutTopReadback p hp n i a).hom
        (actualClosedWeightedPolynomialCoefficient p hp n F) =
      Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) (modelBasePoly p i a F) := by
  let A := CommRingCat.of (Plane k)
  let Q := originalThickCutPolynomialRing k (n i)
  let f := originalClosedCutPolynomialArrow p hp n i a
  let j := original_actual_weighted_closed_to_left p hp n
  let χ := originalThickLaurentCutCoefficient p hp n i a
  let η : A ⟶ CommRingCat.of (Cut p i a) := CommRingCat.ofHom (cutCoeff p i a)
  have hπ : (f ≫ j) ≫ projection p = Spec.map (η ≫ χ) := by
    rw [show f ≫ j = Spec.map χ ≫ cutInclusion p i a from
      original_closed_polynomial_cut_over_affine_Rees p hp n i a,
      Category.assoc, cutInclusion_projection]
    exact (Spec.map_comp η χ).symm
  have hm : originalAffineReadback ((f ≫ j) ≫ projection p) = η ≫ χ :=
    (congrArg (fun q : Spec Q ⟶ Spec A => originalAffineReadback q) hπ).trans
      (original_affine_readback_Spec_map (η ≫ χ))
  have hn : originalAffineReadback ((f ≫ j) ≫ projection p) =
      ((Scheme.ΓSpecIso A).inv ≫ (projection p).appTop) ≫
        j.appTop ≫ f.appTop ≫ (Scheme.ΓSpecIso Q).hom := by
    change ((Scheme.ΓSpecIso A).inv ≫ ((f ≫ j) ≫ projection p).appTop) ≫ (Scheme.ΓSpecIso Q).hom = _
    simp only [Scheme.Hom.comp_appTop, Category.assoc]
  have hh := congrArg (fun q : A ⟶ Q => q.hom F) (hn.symm.trans hm)
  change (originalClosedPolynomialCutTopReadback p hp n i a).hom
      (actualClosedWeightedPolynomialCoefficient p hp n F) =
    Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) (modelBasePoly p i a F)
  exact hh.trans (actualRelativeThickCutToPolynomialQuotient_base p hp i a n F)

end
end EPIPaperI.CriticalOriginalRelativeClosedCoefficientOnPolynomialCut
