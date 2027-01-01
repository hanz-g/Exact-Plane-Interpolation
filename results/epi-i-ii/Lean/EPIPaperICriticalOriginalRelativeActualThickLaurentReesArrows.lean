import EPIPaperICriticalOriginalRelativeActualThickLaurentScheme

/-! Both maps out of the genuine weighted Laurent overlap lie over the
same original affine Rees point. These are affine arrows into the actual
two native denominator charts before quotienting, not chosen model maps. -/
namespace EPIPaperI.CriticalOriginalRelativeActualThickLaurentReesArrows
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualRelativeReesCutRange
open EPIPaperI.CriticalRelativeReesModelToCut
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperRelativeMarkedCutsAndRightCover
open EPIPaperI.CriticalOriginalProperRelativeWeightedLeftHandoff
open EPIPaperI.CriticalOriginalRelativeThickCutQuotientKernel
open EPIPaperI.CriticalOriginalRelativeActualThickCutScheme
open EPIPaperI.CriticalOriginalRelativeActualClosedCutOverlap
open EPIPaperI.CriticalOriginalRelativeThickPolynomialOverlap
open EPIPaperI.CriticalOriginalRelativeActualThickLaurentScheme
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

abbrev originalThickLaurentCutCoefficient (p : Marks k) (hp : Function.Injective (centralMarks p))
    (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    CommRingCat.of (Cut p i a) ⟶ originalThickCutPolynomialRing k (n i) :=
  originalThickCutQuotientRingMap p n i a ≫ originalThickCutCoordinateRingMap p hp n i a

theorem original_closed_polynomial_cut_over_proper (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    originalClosedCutPolynomialArrow p hp n i a ≫ (originalProperRelativeWeighted p hp n).subschemeι =
      Spec.map (originalThickLaurentCutCoefficient p hp n i a) ≫
        cutInclusion p i a ≫ originalRelativeTwoOpenLeft p hp := by
  let E := actualOriginalThickCutPolynomialSchemeIso p hp n i a
  let c := originalClosedCutArrow p hp n i a
  let J := originalProperRelativeWeighted p hp n
  let f := originalProperRelativeMarkedCutMap p hp i a
  let q := (originalClosedCutIdeal p hp n i a).subschemeι
  let g := originalThickLaurentCutCoefficient p hp n i a
  have hc : c ≫ J.subschemeι = q ≫ f := original_closed_cut_over_proper p hp n i a
  have hE : E.hom ≫ q = Spec.map g := actualOriginalThickCutPolynomialSchemeIso_over_cut p hp n i a
  change (E.hom ≫ c) ≫ J.subschemeι = Spec.map g ≫ f
  rw [Category.assoc, hc, ← Category.assoc, hE]

abbrev originalThickLaurentToCutLeft (p : Marks k) (hp : Function.Injective (centralMarks p))
    (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    Spec (originalThickLaurentRing k (n i)) ⟶ Spec (CommRingCat.of (Cut p i a)) :=
  originalThickLaurentLeft k (n i) ≫ Spec.map (originalThickLaurentCutCoefficient p hp n i a)

abbrev originalThickLaurentToCutRight (p : Marks k) (hp : Function.Injective (centralMarks p))
    (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    Spec (originalThickLaurentRing k (n i)) ⟶ Spec (CommRingCat.of (Cut p i (other a))) :=
  originalThickLaurentRight p hp n i a ≫ Spec.map (originalThickLaurentCutCoefficient p hp n i (other a))

theorem original_thick_laurent_two_cuts_same_Rees (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    originalThickLaurentToCutLeft p hp n i a ≫ cutInclusion p i a =
      originalThickLaurentToCutRight p hp n i a ≫ cutInclusion p i (other a) := by
  let L := originalRelativeTwoOpenLeft p hp
  let J := originalProperRelativeWeighted p hp n
  let _ : IsOpenImmersion L := original_proper_relative_left_isOpenImmersion p hp
  apply (cancel_mono L).mp
  have hw := (original_thick_laurent_square p hp n i a).w
  have hh := congrArg
    (fun g : Spec (originalThickLaurentRing k (n i)) ⟶ J.subscheme => g ≫ J.subschemeι) hw
  change
    (originalThickLaurentLeft k (n i) ≫ originalClosedCutPolynomialArrow p hp n i a) ≫
        (originalProperRelativeWeighted p hp n).subschemeι =
    (originalThickLaurentRight p hp n i a ≫ originalClosedCutPolynomialArrow p hp n i (other a)) ≫
        (originalProperRelativeWeighted p hp n).subschemeι at hh
  simp only [Category.assoc] at hh
  rw [original_closed_polynomial_cut_over_proper p hp n i a,
    original_closed_polynomial_cut_over_proper p hp n i (other a)] at hh
  simpa only [originalThickLaurentToCutLeft, originalThickLaurentToCutRight, Category.assoc] using hh

abbrev originalThickLaurentToChartLeft (p : Marks k) (hp : Function.Injective (centralMarks p))
    (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    Spec (originalThickLaurentRing k (n i)) ⟶ Spec (CommRingCat.of (Chart p i a)) :=
  originalThickLaurentToCutLeft p hp n i a ≫ Spec.map (CommRingCat.ofHom (cutMap p i a))

abbrev originalThickLaurentToChartRight (p : Marks k) (hp : Function.Injective (centralMarks p))
    (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    Spec (originalThickLaurentRing k (n i)) ⟶ Spec (CommRingCat.of (Chart p i (other a))) :=
  originalThickLaurentToCutRight p hp n i a ≫ Spec.map (CommRingCat.ofHom (cutMap p i (other a)))

theorem original_thick_laurent_two_charts_same_Rees (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    originalThickLaurentToChartLeft p hp n i a ≫ inclusion p i a =
      originalThickLaurentToChartRight p hp n i a ≫ inclusion p i (other a) := by
  simpa only [originalThickLaurentToChartLeft, originalThickLaurentToChartRight, cutInclusion,
    Category.assoc] using original_thick_laurent_two_cuts_same_Rees p hp n i a

end
end EPIPaperI.CriticalOriginalRelativeActualThickLaurentReesArrows
