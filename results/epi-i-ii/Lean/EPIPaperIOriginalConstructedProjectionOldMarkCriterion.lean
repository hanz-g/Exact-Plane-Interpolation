import EPIPaperIOriginalX0NamedMarkFromActualRatios
import EPIPaperIActualOriginalTenCenterRelativeGlue

/-! Compare the scheme-theoretic fibre kernels for the specified marks on the constructed
projection. The calculation uses that projection throughout. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry BigOperators

namespace EPIPaperI.OriginalConstructedProjectionOldMarkCriterion

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRelativeGlue
open EPIPaperI.OriginalCanonicalMarkedFibreH0
open EPIPaperI.OriginalX0NamedMarkFromActualRatios

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The original label order and every weight are kept, including zero.
All fibres are taken along the *same* constructed projection. -/
theorem original_constructed_centre_and_weighted_fibres_of_named_ratios
    {K : Type u} [Field K] (a b : Fin 10 → K) (n : Fin 10 → ℕ)
    (m : Fin 10 → (Spec (CommRingCat.of K) ⟶ originalPlane K))
    (hW : ∀ i, ⊤ ≤ m i ⁻¹ᵁ originalOpen K)
    (hK : ∀ i, m i ≫ Proj.toSpecCoeff (grade K) = 𝟙 (Spec (CommRingCat.of K)))
    (hX : ∀ i, originalMarkRatioValue (m i) (hW i) 0 = a i)
    (hY : ∀ i, originalMarkRatioValue (m i) (hW i) 1 = b i) :
    let I := actualMarkedCenter a b
    let π := originalTwoOpenProjection a b I rfl
    (⨅ i, (m i).ker) = I ∧
      (∏ i, (pullback.fst π (m i)).ker ^ n i) = fibreWeightedIdeal π a b n := by
  let I := actualMarkedCenter a b
  let π := originalTwoOpenProjection a b I rfl
  have hm (i : Fin 10) : m i = originalPointX₀ (a i) (b i) :=
    original_mark_arrow_eq_of_actual_ratio_values (m i) (hW i) (hK i)
      (a i) (b i) (hX i) (hY i)
  constructor
  · change (⨅ i, (m i).ker) = ⨅ i, (originalPointX₀ (a i) (b i)).ker
    exact congrArg (fun A : Fin 10 → (originalPlane K).IdealSheafData => iInf A)
      (funext fun i => congrArg
        (fun t : Spec (CommRingCat.of K) ⟶ originalPlane K => t.ker) (hm i))
  · change (∏ i, (pullback.fst π (m i)).ker ^ n i) =
      (∏ i, (pullback.fst π (originalPointX₀ (a i) (b i))).ker ^ n i)
    exact Finset.prod_congr rfl (fun i _ => congrArg
      (fun t : Spec (CommRingCat.of K) ⟶ originalPlane K => (pullback.fst π t).ker ^ n i) (hm i))

end EPIPaperI.OriginalConstructedProjectionOldMarkCriterion
