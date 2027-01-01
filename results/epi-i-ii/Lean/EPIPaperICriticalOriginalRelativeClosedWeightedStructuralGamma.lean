import EPIPaperICriticalOriginalRelativeClosedTopChartDetection
import EPIPaperICriticalOriginalThickLaurentPairEqualizer
import EPIPaperICriticalOriginalThickCutOrderedFactorMap
import EPIPaperICriticalOriginalProperRelativeClosedOrderedFatPointCRT

/-! Surjectivity onto the actual structural Γ of the weighted closed
scheme. A single coefficient polynomial is chosen by the exact ordered
fat-point CRT after each pair of original marked charts descends, and
native sheaf uniqueness identifies it with the given global section. -/
namespace EPIPaperI.CriticalOriginalRelativeClosedWeightedStructuralGamma
open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalRelativeReesModelToCut
open EPIPaperI.CriticalActualRelativeSeparatorWeightedContraction
open EPIPaperI.CriticalOriginalRelativeActualThickCutScheme
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport
open EPIPaperI.CriticalOriginalProperRelativeClosedFatPointQuotient
open EPIPaperI.CriticalOriginalProperRelativeClosedOrderedFatPointCRT
open EPIPaperI.CriticalOriginalRelativeClosedCoefficientOnPolynomialCut
open EPIPaperI.CriticalOriginalRelativeClosedTopChartDetection
open EPIPaperI.CriticalOriginalThickLaurentPairEqualizer
open EPIPaperI.CriticalOriginalThickCutOrderedFactorMap
open scoped AlgebraicGeometry BigOperators

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

theorem actual_closed_weighted_affine_quotient_surjective (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) :
    Function.Surjective (actualClosedWeightedAffineQuotient p hp n) := by
  classical
  intro s
  let localValue : ∀ i : Fin 10, Fin 2 → originalThickCutPolynomialRing k (n i) :=
    fun i a => (originalClosedPolynomialCutTopReadback p hp n i a).hom s
  have hlocal : ∀ i : Fin 10, ∃ F : Plane k,
      Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) (modelBasePoly p i 0 F) = localValue i 0 ∧
      Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) (modelBasePoly p i (other 0) F) =
        localValue i (other 0) := by
    intro i
    exact original_actual_thick_compatible_pair_from_same_affine_polynomial p hp n i 0
      (localValue i 0) (localValue i (other 0))
      (original_weighted_closed_top_chart_pair_compatible p hp n i 0 s)
  choose G hG using hlocal
  let E := actualClosedWeightedAffineCRT p hp n
  let jets : ∀ i : Fin 10, Plane k ⧸ sameOrderedFatPointFactor p n i :=
    fun i => Ideal.Quotient.mk (sameOrderedFatPointFactor p n i) (G i)
  let x := E.symm jets
  obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨Ideal.Quotient.mk (originalClosedWeightedAffineJetIdeal p n) P, ?_⟩
  have hmark (i : Fin 10) :
      Ideal.Quotient.mk ((mark p i) ^ n i) P = Ideal.Quotient.mk ((mark p i) ^ n i) (G i) :=
    (actualClosedWeightedAffineCRT_mk_apply p hp n P i).symm.trans
      ((congrArg (fun y => E y i) hP).trans (congrFun (E.apply_symm_apply jets) i))
  apply original_weighted_closed_top_from_actual_chart_readbacks p hp n
  intro i a
  have hc : (originalClosedPolynomialCutTopReadback p hp n i a).hom
      (actualClosedWeightedAffineQuotient p hp n
        (Ideal.Quotient.mk (originalClosedWeightedAffineJetIdeal p n) P)) =
      Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) (modelBasePoly p i a P) :=
    original_closed_polynomial_cut_readback_same_affine_coefficient p hp n i a P
  have hGa : Ideal.Quotient.mk ((exceptionalModelIdeal k) ^ n i) (modelBasePoly p i a (G i)) =
      localValue i a := by
    fin_cases a
    · exact (hG i).1
    · exact (hG i).2
  exact hc.trans ((original_thick_cut_same_ordered_factor_same_coefficient p hp n i a P (G i)
    (hmark i)).trans hGa)

def actualClosedWeightedAffineQuotientEquiv (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) :
    (Plane k ⧸ originalClosedWeightedAffineJetIdeal p n) ≃+*
      Γ((actualWeightedOnProperRelative p hp n).subscheme, ⊤) :=
  RingEquiv.ofBijective (actualClosedWeightedAffineQuotient p hp n)
    ⟨actualClosedWeightedAffineQuotient_injective p hp n, actual_closed_weighted_affine_quotient_surjective p hp n⟩

theorem actual_closed_weighted_ordered_jet_coefficient_bijective (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) :
    Function.Bijective (actualClosedWeightedOrderedJetCoefficient p hp n) :=
  ⟨actualClosedWeightedOrderedJetCoefficient_injective p hp n,
    (actual_closed_weighted_affine_quotient_surjective p hp n).comp
      (actualClosedWeightedAffineCRT p hp n).symm.surjective⟩

end
end EPIPaperI.CriticalOriginalRelativeClosedWeightedStructuralGamma
