import EPIPaperIActualOriginalTenCenterRelativeGlue
import EPIPaperIOriginalCanonicalMarkedFibreH0

/-! Downstream consumer of the actual original relative gluing object.
No replacement projection or implicit geometric hypothesis: both Cartesian
arms are theorems of exactly that object. No new gluing construction. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry BigOperators

namespace EPIPaperI.OriginalConstructedRelativeGlueH0

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRelativeGlue
open EPIPaperI.OriginalChartZeroAffineReesConsumer EPIPaperI.OriginalX0PulledSectionNaturality
open EPIPaperI.OriginalGlobalHomogeneousClosedAtSites EPIPaperI.OriginalReverseH0NativeKernel
open EPIPaperI.OriginalCanonicalMarkedFibreH0

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem native_jet_kernel_bijective_for_the_actual_relative_glue
    {K : Type u} [Field K] (a b : Fin 10 → K) (n : Fin 10 → ℕ)
    (hDistinct : Function.Injective (fun i => (a i, b i))) (D : ℕ) :
    let I := actualMarkedCenter a b
    let π := originalTwoOpenProjection a b I rfl
    let J := fibreWeightedIdeal π a b n
    ∃ (e : (preimage₀ π).toScheme ≅ affineRees (fun i => (a i, b i)))
      (hπ : affineIntoOriginal π (fun i => (a i, b i)) e ≫ π =
        affineπ (fun i => (a i, b i)) ≫ parameterization K)
      (hI : IdealImageCompatibility π (fun i => (a i, b i)) e n J)
      (hW : (J.support : Set (originalTwoOpenGlued a b I rfl)) ⊆ (chartPreimage π : Set _)),
      affineIntoOriginal π (fun i => (a i, b i)) e = originalTwoOpenLeft a b I rfl ∧
      Function.Bijective
        (originalAtSites_to_native_H0 π J (fun i => (a i, b i)) n e hπ hI hDistinct hW D) := by
  let I := actualMarkedCenter a b
  let π := originalTwoOpenProjection a b I rfl
  let j := originalTwoOpenLeft a b I rfl
  let k := originalTwoOpenRight a b I rfl
  exact native_H0_jet_kernel_bijective_on_canonical_marked_fibres
    π a b n hDistinct j (originalTwoOpen_left_cartesian a b I rfl)
    k (originalTwoOpen_right_cartesian a b I rfl) D

end EPIPaperI.OriginalConstructedRelativeGlueH0
