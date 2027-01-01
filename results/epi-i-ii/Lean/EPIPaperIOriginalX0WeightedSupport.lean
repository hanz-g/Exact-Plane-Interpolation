import EPISchemeWeightedIdealSupport
import EPIPaperIActualOriginalTenCenterProjectiveSupportCover

/-! Support of the genuine original projective weighted point-kernel
intersection, with each individual exponent, and its actual π-pullback. -/

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry BigOperators

namespace EPIPaperI.OriginalX0WeightedSupport

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover

universe u v
noncomputable section
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem original_pointKernel_support_eq_range (a b : K) :
    ((originalPointX₀ a b).ker.support : Set (originalPlane K)) =
      Set.range (originalPointX₀ a b) := by
  let m := originalPointX₀ a b
  let _ : IsClosedImmersion m := originalPointX₀_isClosedImmersion a b
  let _ : QuasiCompact m := by
    constructor
    intro V _ _
    exact (Set.toFinite (m ⁻¹' V : Set (PrimeSpectrum K))).isCompact
  change (m.ker.support : Set (originalPlane K)) = Set.range m
  rw [Scheme.Hom.support_ker m, m.isClosedEmbedding.isClosed_range.closure_eq]

private theorem original_pointKernel_mem_support_iff_range
    (a b : K) (x : originalPlane K) :
    x ∈ (originalPointX₀ a b).ker.support ↔ x ∈ Set.range (originalPointX₀ a b) := by
  change x ∈ ((originalPointX₀ a b).ker.support : Set (originalPlane K)) ↔
    x ∈ Set.range (originalPointX₀ a b)
  rw [original_pointKernel_support_eq_range]

private theorem original_pointKernel_support_in_X₀ (a b : K) :
    ((originalPointX₀ a b).ker.support : Set (originalPlane K)) ⊆ (originalOpen K : Set (originalPlane K)) := by
  apply originalTen_centerSupport_subset_X₀ (fun _ : Fin 10 => a) (fun _ : Fin 10 => b)
    (originalPointX₀ a b).ker
  rw [iInf_const]

variable {ι : Type v} [Fintype ι]

/-- The exact original weighted intersection has only the marked support
with positive weights; it is not the uniform power of the reduced center. -/
theorem original_weightedIntersection_support_exact
    (a b : ι → K) (n : ι → ℕ) :
    (((⨅ i, (originalPointX₀ (a i) (b i)).ker ^ n i).support) : Set (originalPlane K)) =
      {x | ∃ i, n i ≠ 0 ∧ x ∈ Set.range (originalPointX₀ (a i) (b i))} := by
  refine (EPI.SchemeWeightedIdealSupport.support_iInf_powers
    (fun i => (originalPointX₀ (a i) (b i)).ker) n).trans ?_
  ext x
  simp only [Set.mem_ofPred_eq, original_pointKernel_mem_support_iff_range]

theorem original_weightedIntersection_support_subset_X₀
    (a b : ι → K) (n : ι → ℕ) :
    (((⨅ i, (originalPointX₀ (a i) (b i)).ker ^ n i).support) : Set (originalPlane K)) ⊆
      (originalOpen K : Set (originalPlane K)) := by
  rw [EPI.SchemeWeightedIdealSupport.support_iInf_powers
    (fun i => (originalPointX₀ (a i) (b i)).ker) n]
  intro x hx
  obtain ⟨i, _hi, hmem⟩ := hx
  exact original_pointKernel_support_in_X₀ (a i) (b i) hmem

/-- This supplies hW for the same original π and the same actual J to
which the literal pullback identity applies. It does not identify an
otherwise independently named Cartier ideal with that pullback. -/
theorem original_weighted_pullback_support_in_preimage₀
    {Y : Scheme.{u}} (π : Y ⟶ originalPlane K) (a b : ι → K) (n : ι → ℕ)
    (J : Y.IdealSheafData)
    (hJ : J = (⨅ i, (originalPointX₀ (a i) (b i)).ker ^ n i).comap π) :
    (J.support : Set Y) ⊆ (π ⁻¹ᵁ originalOpen K : Set Y) := by
  rw [hJ, Scheme.IdealSheafData.support_comap]
  intro y hy
  exact original_weightedIntersection_support_subset_X₀ a b n hy

/-- Product form of the same support computation, with the actual factors,
including zero weights and an empty family. -/
theorem original_weightedProduct_support_exact
    (a b : ι → K) (n : ι → ℕ) :
    ((((∏ i, (originalPointX₀ (a i) (b i)).ker ^ n i) :
      (originalPlane K).IdealSheafData).support) : Set (originalPlane K)) =
      {x | ∃ i, n i ≠ 0 ∧ x ∈ Set.range (originalPointX₀ (a i) (b i))} := by
  refine (EPI.SchemeWeightedIdealSupport.support_finset_product_powers
    (fun i => (originalPointX₀ (a i) (b i)).ker) n Finset.univ).trans ?_
  ext x
  simp only [EPI.SchemeWeightedIdealSupport.activeSupport, Set.mem_ofPred_eq, Finset.mem_univ,
    true_and, original_pointKernel_mem_support_iff_range]

end
end EPIPaperI.OriginalX0WeightedSupport
