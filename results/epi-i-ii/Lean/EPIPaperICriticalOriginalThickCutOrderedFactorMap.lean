import EPIPaperICriticalOriginalRelativeActualThickCutQuotient

/-! On every true marked polynomial quotient chart, affine coefficients
factor through that same ordered fat-point quotient, not the quotient of
another mark or just the radical. The exact CRT can therefore match both
chart coefficients by matching a single original factor. -/
namespace EPIPaperI.CriticalOriginalThickCutOrderedFactorMap
open AlgebraicGeometry CategoryTheory MvPolynomial
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualRelativeReesCutWeightedIdeal
open EPIPaperI.CriticalRelativeReesModelToCut
open EPIPaperI.CriticalActualRelativeSeparatorWeightedContraction
open EPIPaperI.CriticalOriginalRelativeActualThickCutQuotient
open scoped BigOperators

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

theorem original_own_power_maps_to_same_weighted_cut_ideal (p : Marks k) (n : Fin 10 → ℕ)
    (i : Fin 10) (a : Fin 2) :
    ((mark p i) ^ n i).map (cutCoeff p i a) = originalActualThickCutIdeal p i a n := by
  change ((mark p i) ^ n i).map (cutCoeff p i a) =
    (∏ j : Fin 10, (mark p j) ^ n j).map (cutCoeff p i a)
  rw [Ideal.map_pow, original_cut_own_mark_principal, Ideal.span_singleton_pow,
    original_cut_weighted_product_principal]

def originalThickCutOrderedFactorMap (p : Marks k) (hp : Function.Injective (centralMarks p))
    (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    (Plane k ⧸ ((mark p i) ^ n i)) →+* (Plane k ⧸ (exceptionalModelIdeal k) ^ n i) := by
  let f := (Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i)).comp (modelBasePoly p i a)
  refine Ideal.Quotient.lift ((mark p i) ^ n i) f ?_
  intro F hF
  have hF' : cutCoeff p i a F ∈ originalActualThickCutIdeal p i a n :=
    (original_own_power_maps_to_same_weighted_cut_ideal p n i a) ▸ Ideal.mem_map_of_mem (cutCoeff p i a) hF
  have hz : Ideal.Quotient.mk (originalActualThickCutIdeal p i a n) (cutCoeff p i a F) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hF'
  change Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) (modelBasePoly p i a F) = 0
  rw [← actualRelativeThickCutToPolynomialQuotient_base p hp i a n F, hz, map_zero]

theorem original_thick_cut_ordered_factor_mk (p : Marks k) (hp : Function.Injective (centralMarks p))
    (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) (F : Plane k) :
    originalThickCutOrderedFactorMap p hp n i a (Ideal.Quotient.mk ((mark p i) ^ n i) F) =
      Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) (modelBasePoly p i a F) :=
  rfl

theorem original_thick_cut_same_ordered_factor_same_coefficient (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2)
    (F G : Plane k)
    (h : Ideal.Quotient.mk ((mark p i) ^ n i) F = Ideal.Quotient.mk ((mark p i) ^ n i) G) :
    Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) (modelBasePoly p i a F) =
      Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) (modelBasePoly p i a G) :=
  congrArg (originalThickCutOrderedFactorMap p hp n i a) h

end
end EPIPaperI.CriticalOriginalThickCutOrderedFactorMap
