import EPIPaperICriticalOriginalRelativeActualThickCutScheme
import EPIPaperICriticalOriginalRelativeActualClosedCutOverlap

/-! Compute the inverse image of the other actual thick marked chart in
the literal power quotient coordinates of this chart. The defining element
is the image of its polynomial ratio coordinate, not the exceptional axis. -/
namespace EPIPaperI.CriticalOriginalRelativeThickPolynomialOverlap
open AlgebraicGeometry CategoryTheory MvPolynomial
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalRelativeReesModelToCut
open EPIPaperI.CriticalOriginalProperRelativeWeightedLeftHandoff
open EPIPaperI.CriticalOriginalRelativeActualThickCutQuotient
open EPIPaperI.CriticalOriginalRelativeThickCutQuotientKernel
open EPIPaperI.CriticalOriginalRelativeActualThickCutScheme
open EPIPaperI.CriticalOriginalRelativeActualClosedCutOverlap
open EPIPaperI.CriticalActualRelativeSeparatorWeightedContraction
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

def originalClosedCutPolynomialArrow (p : Marks k) (hp : Function.Injective (centralMarks p))
    (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    Spec (originalThickCutPolynomialRing k (n i)) ⟶ (originalProperRelativeWeighted p hp n).subscheme :=
  (actualOriginalThickCutPolynomialSchemeIso p hp n i a).hom ≫
    originalClosedCutArrow p hp n i a

instance original_closed_polynomial_cut_isOpenImmersion (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    IsOpenImmersion (originalClosedCutPolynomialArrow p hp n i a) := by
  unfold originalClosedCutPolynomialArrow
  infer_instance

theorem original_closed_polynomial_cut_opensRange (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    (originalClosedCutPolynomialArrow p hp n i a).opensRange =
      (originalClosedCutArrow p hp n i a).opensRange := by
  change ((actualOriginalThickCutPolynomialSchemeIso p hp n i a).hom ≫
    originalClosedCutArrow p hp n i a).opensRange = _
  exact Scheme.Hom.opensRange_comp_of_isIso _ _

theorem original_closed_polynomial_cut_preimage_opposite (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    originalClosedCutPolynomialArrow p hp n i a ⁻¹ᵁ
        (originalClosedCutPolynomialArrow p hp n i (other a)).opensRange =
      PrimeSpectrum.basicOpen (Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) (X (1 : Fin 2))) := by
  let e := actualOriginalThickCutPolynomialSchemeIso p hp n i a
  let f := originalClosedCutArrow p hp n i a
  let q := (originalClosedCutIdeal p hp n i a).subschemeι
  let V := (originalClosedCutArrow p hp n i (other a)).opensRange
  let r := cutMap p i a (ratio p i a (other a))
  let U : (Spec (CommRingCat.of (Cut p i a))).Opens := PrimeSpectrum.basicOpen r
  let g := originalThickCutQuotientRingMap p n i a ≫ originalThickCutCoordinateRingMap p hp n i a
  let z : originalThickCutPolynomialRing k (n i) :=
    Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) (X (1 : Fin 2))
  rw [original_closed_polynomial_cut_opensRange]
  change (e.hom ≫ f) ⁻¹ᵁ V = PrimeSpectrum.basicOpen z
  have hpre : f ⁻¹ᵁ V = q ⁻¹ᵁ U :=
    original_closed_cut_preimage_same_label_other_cut p hp n i a (other a)
  have hcomm : e.hom ≫ q = Spec.map g :=
    actualOriginalThickCutPolynomialSchemeIso_over_cut p hp n i a
  have hr : g.hom r = z := by
    change actualRelativeThickCutToPolynomialQuotient p hp i a n
      (Ideal.Quotient.mk (originalActualThickCutIdeal p i a n) r) = z
    exact actualRelativeThickCutToPolynomialQuotient_ratio p hp i a n
  rw [Scheme.Hom.comp_preimage, hpre, ← Scheme.Hom.comp_preimage, hcomm]
  exact (SpecMap_preimage_basicOpen g r).trans
    (congrArg (fun v : originalThickCutPolynomialRing k (n i) => PrimeSpectrum.basicOpen v) hr)

end
end EPIPaperI.CriticalOriginalRelativeThickPolynomialOverlap
