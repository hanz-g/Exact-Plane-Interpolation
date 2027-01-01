import EPIPaperICriticalOriginalThickLaurentActualClearing
import EPIPaperICriticalOriginalLaurentCompatibleAffineLift
import EPIPaperICriticalOriginalThickLaurentRightInjective

/-! The compatible pair on the actual two weighted charts of a single
original mark comes from an affine polynomial on the original base.
The construction uses its exact ℕ wedge and right restriction detection. -/
namespace EPIPaperI.CriticalOriginalThickLaurentPairEqualizer
open AlgebraicGeometry CategoryTheory MvPolynomial
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalRelativeReesModelToCut
open EPIPaperI.CriticalActualRelativeSeparatorWeightedContraction
open EPIPaperI.CriticalOriginalRelativeActualThickCutScheme
open EPIPaperI.CriticalOriginalRelativeActualThickLaurentScheme
open EPIPaperI.CriticalOriginalRelativeThickLaurentAffineReadback
open EPIPaperI.CriticalOriginalThickLaurentLeftMap
open EPIPaperI.CriticalOriginalRelativeThickLaurentActualTransition
open EPIPaperI.CriticalOriginalThickLaurentActualClearing
open EPIPaperI.CriticalLaurentClearedSupport
open EPIPaperI.CriticalOriginalLaurentCompatibleAffineLift
open EPIPaperI.CriticalOriginalThickLaurentRightInjective
open scoped BigOperators

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

theorem original_actual_thick_compatible_pair_from_same_affine_polynomial (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2)
    (x y : originalThickCutPolynomialRing k (n i))
    (h : (originalThickLaurentCoeffMap k (n i)).hom x =
      (originalAffineReadback (originalThickLaurentRight p hp n i a)).hom y) :
    ∃ F : Plane k,
      Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) (modelBasePoly p i a F) = x ∧
      Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) (modelBasePoly p i (other a) F) = y := by
  classical
  let I := (exceptionalModelIdeal k) ^ n i
  let q := Ideal.Quotient.mk I
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective y
  let B := G.support.sup (fun d => d (1 : Fin 2))
  have hB : ∀ d ∈ G.support, d 1 ≤ B := by
    intro d hd
    exact Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e (1 : Fin 2)) hd
  have hc := original_thick_laurent_compatibility_clears p hp n i a B P G hB h
  have hw : ∀ d ∈ P.support, d 0 < n i → d 1 ≤ d 0 :=
    fun d hd hm => original_cleared_overlap_no_low_axis_outside_wedge (n i) B P G hc d hd hm
  let F := originalLaurentWedgeLift p i a (n i) P
  have hF : q (modelBasePoly p i a F) = q P :=
    original_modelBase_lifts_low_Laurent_wedge p i a (n i) P hw
  refine ⟨F, hF, ?_⟩
  apply original_thick_laurent_right_restriction_injective p hp n i a
  change (originalThickLaurentRightReadback p hp n i a).hom (q (modelBasePoly p i (other a) F)) =
    (originalThickLaurentRightReadback p hp n i a).hom (q G)
  rw [original_thick_laurent_right_on_actual_base p hp n i a F, hF]
  exact h

end
end EPIPaperI.CriticalOriginalThickLaurentPairEqualizer
