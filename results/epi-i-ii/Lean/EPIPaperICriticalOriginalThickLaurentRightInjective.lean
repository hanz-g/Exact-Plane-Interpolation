import EPIPaperICriticalOriginalThickRatioLocalizationInjective

/-! The actual right restriction is also injective, by interchanging
the two genuine pullback projections. This is not inferred from the
formula for one generator or from reducedness of the weighted scheme. -/
namespace EPIPaperI.CriticalOriginalThickLaurentRightInjective
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalRelativeReesModelToCut
open EPIPaperI.CriticalOriginalRelativeThickPolynomialOverlap
open EPIPaperI.CriticalOriginalRelativeActualThickLaurentScheme
open EPIPaperI.CriticalOriginalRelativeActualReesRatioReciprocal
open EPIPaperI.CriticalOriginalRelativeThickLaurentAffineReadback
open EPIPaperI.CriticalOriginalThickRatioLocalizationInjective
open EPIPaperI.CriticalOriginalThickLaurentLeftMap
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

theorem original_affine_readback_comp {A B C : CommRingCat.{u}} (f : Spec A ⟶ Spec B)
    (g : Spec B ⟶ Spec C) :
    originalAffineReadback (f ≫ g) =
      originalAffineReadback g ≫ originalAffineReadback f := by
  change ((Scheme.ΓSpecIso C).inv ≫ (f ≫ g).appTop) ≫ (Scheme.ΓSpecIso A).hom =
    (((Scheme.ΓSpecIso C).inv ≫ g.appTop) ≫ (Scheme.ΓSpecIso B).hom) ≫
      ((Scheme.ΓSpecIso B).inv ≫ f.appTop) ≫ (Scheme.ΓSpecIso A).hom
  simp only [Scheme.Hom.comp_appTop, Category.assoc, Iso.hom_inv_id_assoc]

private theorem original_other_twice (a : Fin 2) : other (other a) = a := by
  fin_cases a <;> decide

theorem original_thick_laurent_right_restriction_injective (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    Function.Injective (originalAffineReadback (originalThickLaurentRight p hp n i a)).hom := by
  let L := originalThickLaurentRing k (n i)
  let l := originalThickLaurentLeft k (n i)
  let r := originalThickLaurentRight p hp n i a
  let f := originalClosedCutPolynomialArrow p hp n i a
  let g := originalClosedCutPolynomialArrow p hp n i (other a)
  have h₁ : IsPullback r l g f := (original_thick_laurent_square p hp n i a).flip
  have h₂ : IsPullback l (originalThickLaurentRight p hp n i (other a)) g f := by
    simpa only [original_other_twice] using original_thick_laurent_square p hp n i (other a)
  let E : Spec L ≅ Spec L := h₁.isoIsPullback _ _ h₂
  have hE : E.hom ≫ l = r := h₁.isoIsPullback_hom_fst _ _ h₂
  have hcompose : originalAffineReadback r =
      originalAffineReadback l ≫ originalAffineReadback E.hom :=
    (congrArg (fun j => originalAffineReadback j) hE).symm.trans (original_affine_readback_comp E.hom l)
  have hl : originalAffineReadback l = originalThickLaurentCoeffMap k (n i) :=
    original_thick_laurent_left_affine_readback k (n i)
  let _ : IsIso E.hom.appTop := Scheme.Γ.map_isIso E.hom.op
  let _ : IsIso (originalAffineReadback E.hom) := by
    change IsIso (((Scheme.ΓSpecIso L).inv ≫ E.hom.appTop) ≫ (Scheme.ΓSpecIso L).hom)
    infer_instance
  have hinj : Function.Injective (originalAffineReadback E.hom).hom :=
    (asIso (originalAffineReadback E.hom)).commRingCatIsoToRingEquiv.injective
  change Function.Injective (originalAffineReadback r).hom
  rw [hcompose]
  rw [hl]
  exact hinj.comp (original_thick_ratio_localization_injective (k := k) (n i))

end
end EPIPaperI.CriticalOriginalThickLaurentRightInjective
