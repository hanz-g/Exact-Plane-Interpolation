import EPIPaperIOriginalNamedFibreIdealProduct
import EPIPaperIOriginalLabelledPointDisjointness
import EPISchemeWeightedIdealProducts

/-! Whole-scheme hJ for the actual named weighted product, not a pointwise
support comparison. No chart equality, flatness, hW, or affine Y is assumed. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry BigOperators

namespace EPIPaperI.OriginalNamedWeightedIdealHandoff

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.OriginalNamedFibreIdealProduct
open EPIPaperI.OriginalLabelledPointDisjointness

universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

theorem original_named_weighted_ideal_eq_base_intersection_pullback
    {K : Type u} [Field K] {ι : Type v} [Fintype ι] {Y : Scheme.{u}}
    (π : Y ⟶ originalPlane K) (a b : ι → K) (n : ι → ℕ)
    (hd : Function.Injective (fun i => (a i, b i)))
    (E : ι → Scheme.{u}) (e : ∀ i, E i ⟶ Y)
    (k : ∀ i, E i ⟶ Spec (CommRingCat.of K))
    (hfibre : ∀ i, IsPullback (e i) (k i) π (originalPointX₀ (a i) (b i)))
    (J : Y.IdealSheafData) (hNamed : J = ∏ i, (e i).ker ^ n i) :
    J = (⨅ i, (originalPointX₀ (a i) (b i)).ker ^ n i).comap π := by
  have hBase : (∏ i, (originalPointX₀ (a i) (b i)).ker ^ n i) =
      ⨅ i, (originalPointX₀ (a i) (b i)).ker ^ n i :=
    EPI.SchemeWeightedIdealProducts.prod_powers_eq_iInf_of_pairwise_disjoint_support
      (fun i => (originalPointX₀ (a i) (b i)).ker) n
      (original_markKernel_pairwise_disjoint_support a b hd)
  exact hNamed.trans ((named_fibre_weighted_product_eq_pullback π a b n E e k hfibre).trans
    (congrArg (fun I : (originalPlane K).IdealSheafData => I.comap π) hBase))

end EPIPaperI.OriginalNamedWeightedIdealHandoff
