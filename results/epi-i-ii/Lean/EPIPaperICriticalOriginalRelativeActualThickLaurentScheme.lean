import EPIPaperICriticalOriginalRelativeThickPolynomialOverlap

/-! The actual common open of the two original closed polynomial cuts.
Its left map is the localization at the original ratio class; its right
map is the other projection of the very same native scheme pullback. -/
namespace EPIPaperI.CriticalOriginalRelativeActualThickLaurentScheme
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalRelativeReesModelToCut
open EPIPaperI.CriticalActualRelativeSeparatorWeightedContraction
open EPIPaperI.CriticalOriginalRelativeActualThickCutScheme
open EPIPaperI.CriticalOriginalRelativeThickPolynomialOverlap
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

abbrev thickRatioClass (k : Type u) [Field k] (m : ℕ) : originalThickCutPolynomialRing k m :=
  Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ m) (X (1 : Fin 2))

abbrev originalThickLaurentRing (k : Type u) [Field k] (m : ℕ) : CommRingCat.{u} :=
  CommRingCat.of (Localization.Away (thickRatioClass k m))

abbrev originalThickLaurentLeft (k : Type u) [Field k] (m : ℕ) :
    Spec (originalThickLaurentRing k m) ⟶ Spec (originalThickCutPolynomialRing k m) :=
  Spec.map (CommRingCat.ofHom (algebraMap (originalThickCutPolynomialRing k m)
    (originalThickLaurentRing k m)))

private theorem original_thick_laurent_range_eq_fst (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    Set.range (originalThickLaurentLeft k (n i)) =
      Set.range (pullback.fst (originalClosedCutPolynomialArrow p hp n i a)
        (originalClosedCutPolynomialArrow p hp n i (other a))) := by
  let f := originalClosedCutPolynomialArrow p hp n i a
  let g := originalClosedCutPolynomialArrow p hp n i (other a)
  let l := originalThickLaurentLeft k (n i)
  have hl : l.opensRange = PrimeSpectrum.basicOpen (thickRatioClass k (n i)) :=
    Scheme.Hom.opensRange_localizationAway (thickRatioClass k (n i))
  have hr : (pullback.fst f g).opensRange = PrimeSpectrum.basicOpen (thickRatioClass k (n i)) :=
    (Scheme.Hom.opensRange_pullbackFst g f).trans
      (original_closed_polynomial_cut_preimage_opposite p hp n i a)
  change l.opensRange.carrier = (pullback.fst f g).opensRange.carrier
  exact congrArg (fun V : (Spec (originalThickCutPolynomialRing k (n i))).Opens => V.carrier)
    (hl.trans hr.symm)

def originalThickLaurentIsoPullback (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    Spec (originalThickLaurentRing k (n i)) ≅
      pullback (originalClosedCutPolynomialArrow p hp n i a)
        (originalClosedCutPolynomialArrow p hp n i (other a)) :=
  IsOpenImmersion.isoOfRangeEq (originalThickLaurentLeft k (n i))
    (pullback.fst (originalClosedCutPolynomialArrow p hp n i a)
      (originalClosedCutPolynomialArrow p hp n i (other a)))
    (original_thick_laurent_range_eq_fst p hp n i a)

def originalThickLaurentRight (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    Spec (originalThickLaurentRing k (n i)) ⟶ Spec (originalThickCutPolynomialRing k (n i)) :=
  (originalThickLaurentIsoPullback p hp n i a).hom ≫ pullback.snd
    (originalClosedCutPolynomialArrow p hp n i a)
    (originalClosedCutPolynomialArrow p hp n i (other a))

theorem original_thick_laurent_over_left (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    (originalThickLaurentIsoPullback p hp n i a).hom ≫
      pullback.fst (originalClosedCutPolynomialArrow p hp n i a)
        (originalClosedCutPolynomialArrow p hp n i (other a)) =
      originalThickLaurentLeft k (n i) :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ (original_thick_laurent_range_eq_fst p hp n i a)

theorem original_thick_laurent_square (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    IsPullback (originalThickLaurentLeft k (n i)) (originalThickLaurentRight p hp n i a)
      (originalClosedCutPolynomialArrow p hp n i a)
      (originalClosedCutPolynomialArrow p hp n i (other a)) := by
  let f := originalClosedCutPolynomialArrow p hp n i a
  let g := originalClosedCutPolynomialArrow p hp n i (other a)
  let E := originalThickLaurentIsoPullback p hp n i a
  let l := originalThickLaurentLeft k (n i)
  have hl : E.hom ≫ pullback.fst f g = l := original_thick_laurent_over_left p hp n i a
  have hs : l ≫ f = (E.hom ≫ pullback.snd f g) ≫ g := by
    rw [← hl, Category.assoc, pullback.condition, Category.assoc]
  exact IsPullback.of_iso_pullback ⟨hs⟩ E hl rfl

end
end EPIPaperI.CriticalOriginalRelativeActualThickLaurentScheme
