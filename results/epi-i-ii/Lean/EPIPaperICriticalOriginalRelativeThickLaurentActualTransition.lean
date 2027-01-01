import EPIPaperICriticalOriginalThickLaurentLeftMap

/-! The genuine right chart map on the original thick Laurent overlap
fixes the same DVR, sends the other exceptional axis to x*z, and sends
the other ratio to z⁻¹. These are readbacks of its actual scheme morphism. -/
namespace EPIPaperI.CriticalOriginalRelativeThickLaurentActualTransition
open AlgebraicGeometry CategoryTheory MvPolynomial
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalRelativeReesModelToCut
open EPIPaperI.CriticalActualRelativeSeparatorWeightedContraction
open EPIPaperI.CriticalOriginalRelativeActualThickCutScheme
open EPIPaperI.CriticalOriginalRelativeActualThickLaurentScheme
open EPIPaperI.CriticalOriginalRelativeActualThickLaurentReesArrows
open EPIPaperI.CriticalOriginalRelativeActualReesRatioReciprocal
open EPIPaperI.CriticalOriginalRelativeThickLaurentAffineReadback
open EPIPaperI.CriticalOriginalThickLaurentLeftMap
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

abbrev originalThickLaurentRightReadback (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    originalThickCutPolynomialRing k (n i) ⟶ originalThickLaurentRing k (n i) :=
  originalAffineReadback (originalThickLaurentRight p hp n i a)

private theorem original_other_other (a : Fin 2) : other (other a) = a := by
  fin_cases a <;> decide

theorem original_thick_laurent_right_ratio (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    (originalThickLaurentRightReadback p hp n i a).hom (thickRatioClass k (n i)) =
      IsLocalization.Away.invSelf (S := originalThickLaurentRing k (n i)) (thickRatioClass k (n i)) := by
  let L := originalThickLaurentRing k (n i)
  let l := originalThickLaurentToChartLeft p hp n i a
  let r := originalThickLaurentToChartRight p hp n i a
  let z := thickRatioClass k (n i)
  have hΓ := original_chart_ratios_mul_eq_one_of_same_Proj p i a (other a) l r
    (original_thick_laurent_two_charts_same_Rees p hp n i a)
  have hh := congrArg (Scheme.ΓSpecIso L).hom.hom hΓ
  rw [map_mul, map_one] at hh
  change (originalAffineReadback l).hom (ratio p i a (other a)) *
    (originalAffineReadback r).hom (ratio p i (other a) a) = 1 at hh
  have hl : (originalAffineReadback l).hom (ratio p i a (other a)) = (originalThickLaurentCoeffMap k (n i)).hom z := by
    calc
      _ = (originalAffineReadback (originalThickLaurentLeft k (n i))).hom z :=
        original_affine_readback_cut_ratio p hp n i a (originalThickLaurentLeft k (n i))
      _ = _ := by rw [original_thick_laurent_left_affine_readback]
  have hr : (originalAffineReadback r).hom (ratio p i (other a) a) =
      (originalThickLaurentRightReadback p hp n i a).hom z := by
    simpa only [original_other_other] using
      (original_affine_readback_cut_ratio p hp n i (other a) (originalThickLaurentRight p hp n i a))
  rw [hl, hr] at hh
  have hzi : (originalThickLaurentCoeffMap k (n i)).hom z *
      IsLocalization.Away.invSelf (S := L) z = 1 :=
    original_away_coefficient_mul_inverse (originalThickCutPolynomialRing k (n i)) z
  have hz : IsUnit ((originalThickLaurentCoeffMap k (n i)).hom z) :=
    isUnit_iff_exists_inv.mpr ⟨_, hzi⟩
  exact hz.mul_left_cancel (hh.trans hzi.symm)

theorem original_thick_laurent_right_on_actual_base (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) (F : Plane k) :
    (originalThickLaurentRightReadback p hp n i a).hom
        (Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) (modelBasePoly p i (other a) F)) =
      (originalThickLaurentCoeffMap k (n i)).hom
        (Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) (modelBasePoly p i a F)) := by
  let L := originalThickLaurentRing k (n i)
  let x := originalThickLaurentToCutLeft p hp n i a
  let y := originalThickLaurentToCutRight p hp n i a
  let f := Spec.map (CommRingCat.ofHom (cutCoeff p i a))
  let g := Spec.map (CommRingCat.ofHom (cutCoeff p i (other a)))
  let I := (exceptionalModelIdeal k) ^ n i
  have hc : x ≫ f = y ≫ g := by
    have hh := congrArg
      (fun u : Spec L ⟶ Proj (reesAlgebra.grade (center p)) => u ≫ projection p)
      (original_thick_laurent_two_cuts_same_Rees p hp n i a)
    change (x ≫ cutInclusion p i a) ≫ projection p =
      (y ≫ cutInclusion p i (other a)) ≫ projection p at hh
    simp only [Category.assoc, cutInclusion_projection] at hh
    exact hh
  have hh := congrArg (fun u : Spec L ⟶ Spec (CommRingCat.of (Plane k)) =>
    (originalAffineReadback u).hom F) hc
  have hl : (originalAffineReadback (x ≫ f)).hom F =
      (originalAffineReadback (originalThickLaurentLeft k (n i))).hom
        (Ideal.Quotient.mk I (modelBasePoly p i a F)) :=
    original_affine_readback_cut_base p hp n i a (originalThickLaurentLeft k (n i)) F
  have hr : (originalAffineReadback (y ≫ g)).hom F =
      (originalThickLaurentRightReadback p hp n i a).hom
        (Ideal.Quotient.mk I (modelBasePoly p i (other a) F)) :=
    original_affine_readback_cut_base p hp n i (other a) (originalThickLaurentRight p hp n i a) F
  rw [hl, hr, original_thick_laurent_left_affine_readback] at hh
  exact hh.symm

theorem original_thick_laurent_right_axis (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    (originalThickLaurentRightReadback p hp n i a).hom
        (Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) (X (0 : Fin 2))) =
      (originalThickLaurentCoeffMap k (n i)).hom
        (Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) (X (0 : Fin 2) * X (1 : Fin 2))) := by
  have h := original_thick_laurent_right_on_actual_base p hp n i a (axis p i (other a))
  rw [modelBasePoly_axis, ite_eq_left rfl, modelBasePoly_axis, ite_eq_right (other_ne a)] at h
  exact h

theorem original_thick_laurent_right_DVR (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) (c : Base k) :
    (originalThickLaurentRightReadback p hp n i a).hom
        (Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) (C c)) =
      (originalThickLaurentCoeffMap k (n i)).hom
        (Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) (C c)) := by
  simpa only [modelBasePoly_C] using original_thick_laurent_right_on_actual_base p hp n i a (C c)

end
end EPIPaperI.CriticalOriginalRelativeThickLaurentActualTransition
