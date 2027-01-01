import EPIPaperIOriginalX0WeightedSupport
import EPIPaperIOriginalX0PulledSectionNaturality
import EPISchemeActualIdealTimesModuleClosedKernel

/-! The support of the original pulled weighted ideal consists exactly of
the fibres over the active original marks. On an open avoiding those
fibres the actual original closed unit vanishes. -/

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalWeightedPullbackSupportFibre

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.OriginalX0WeightedSupport
open EPIPaperI.OriginalX0PulledSectionNaturality
open EPI.SchemeActualIdealTimesModule
open EPI.SchemeActualIdealTimesModuleClosedKernel (closedUnit product_inclusion_closedUnit_app_eq_zero)

universe u v
variable {K : Type u} [Field K] {ι : Type v} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem original_weighted_pullback_support_exact
    {Y : Scheme.{u}} (π : Y ⟶ originalPlane K) (a b : ι → K) (n : ι → ℕ)
    (J : Y.IdealSheafData)
    (hJ : J = (⨅ i, (originalPointX₀ (a i) (b i)).ker ^ n i).comap π) :
    (J.support : Set Y) =
      {y | ∃ i, n i ≠ 0 ∧ π y ∈ Set.range (originalPointX₀ (a i) (b i))} := by
  let I : (originalPlane K).IdealSheafData :=
    ⨅ i, (originalPointX₀ (a i) (b i)).ker ^ n i
  have hs : J.support = I.support.preimage π.continuous :=
    (congrArg (fun S : Y.IdealSheafData => S.support) hJ).trans (I.support_comap π)
  have hc := congrArg (fun S : TopologicalSpace.Closeds Y => (S : Set Y)) hs
  change (J.support : Set Y) = π ⁻¹' (I.support : Set (originalPlane K)) at hc
  refine hc.trans ?_
  change π ⁻¹' (((⨅ i, (originalPointX₀ (a i) (b i)).ker ^ n i).support) :
    Set (originalPlane K)) = _
  exact (congrArg (fun S : Set (originalPlane K) => π ⁻¹' S)
    (original_weightedIntersection_support_exact a b n)).trans rfl

theorem original_pulledTwist_closedUnit_vanishes_away_from_active_fibres
    {Y : Scheme.{u}} (π : Y ⟶ originalPlane K) (a b : ι → K) (n : ι → ℕ)
    (J : Y.IdealSheafData)
    (hJ : J = (⨅ i, (originalPointX₀ (a i) (b i)).ker ^ n i).comap π)
    (D : ℕ) (U : Y.Opens)
    (hAvoid : ∀ y ∈ U, ∀ i, n i ≠ 0 → π y ∉ Set.range (originalPointX₀ (a i) (b i)))
    (s : Γ(pulledTwist π D, U)) :
    Scheme.Modules.Hom.app (X := Y) (closedUnit J (pulledTwist π D)) U s = 0 := by
  have hU : U ≤ J.support.compl := by
    intro y hy hyJ
    have hy' : y ∈ {z | ∃ i, n i ≠ 0 ∧ π z ∈ Set.range (originalPointX₀ (a i) (b i))} :=
      original_weighted_pullback_support_exact π a b n J hJ ▸ hyJ
    obtain ⟨i, hi, hm⟩ := hy'
    exact hAvoid y hy i hi hm
  let M := pulledTwist π D
  obtain ⟨t, ht⟩ := (inclusion_app_offSupport_bijective J M U hU).2 s
  exact (congrArg (fun z : Γ(M, U) =>
      Scheme.Modules.Hom.app (X := Y) (closedUnit J M) U z) ht).symm.trans
    (product_inclusion_closedUnit_app_eq_zero J M U t)

end EPIPaperI.OriginalWeightedPullbackSupportFibre
