import EPIPaperIOriginalX0WeightedComapAffineReadback
import EPIPaperIOriginalX0WeightedSupport
import EPIPaperIOpenIdealRestriction
import EPISchemeWeightedIdealSupport
import EPISchemeActualIdealEqualityOnSupportingOpen

/-! Same native global comparison P, proved from the one original affine
chart and the unit ideals outside its inverse image. No new vendor objects.
The supplied named Cartesian fibres are not replaced by new closed subschemes. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry BigOperators

namespace EPIPaperI.OriginalNamedFibreIdealProduct

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.OriginalX0WeightedSupport
open EPIPaperI.OriginalX0WeightedComapAffineReadback

universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem original_fibre_kernel_support_in_X₀
    {K : Type u} [Field K] {Y : Scheme.{u}}
    (π : Y ⟶ originalPlane K) (a b : K) :
    ((((originalPointX₀ a b).ker.comap π).support) : Set Y) ⊆
      (π ⁻¹ᵁ originalOpen K : Set Y) :=
  original_weighted_pullback_support_in_preimage₀ π
    (fun _ : Unit => a) (fun _ => b) (fun _ => 1)
    ((originalPointX₀ a b).ker.comap π) (by simp only [pow_one, iInf_const])

/-- The static proof of the exact original weighted-product statement does
not require distinctness. Each selected base mark lies in D₊(X₀), all
comparison outside its preimage is comparison of unit ideals. -/
theorem named_fibre_weighted_product_eq_pullback
    {K : Type u} [Field K] {ι : Type v} [Fintype ι] {Y : Scheme.{u}}
    (π : Y ⟶ originalPlane K) (a b : ι → K) (n : ι → ℕ)
    (E : ι → Scheme.{u}) (e : ∀ i, E i ⟶ Y)
    (k : ∀ i, E i ⟶ Spec (CommRingCat.of K))
    (hfibre : ∀ i, IsPullback (e i) (k i) π (originalPointX₀ (a i) (b i))) :
    (∏ i, (e i).ker ^ n i) = (∏ i, (originalPointX₀ (a i) (b i)).ker ^ n i).comap π := by
  let I : ι → (originalPlane K).IdealSheafData := fun i => (originalPointX₀ (a i) (b i)).ker
  let A : Y.IdealSheafData := (∏ i, I i ^ n i).comap π
  let B : Y.IdealSheafData := ∏ i, ((I i).comap π) ^ n i
  let W := π ⁻¹ᵁ originalOpen K
  have hA : (A.support : Set Y) ⊆ (W : Set Y) := by
    have hs : (A.support : Set Y) =
        π ⁻¹' (((∏ i, I i ^ n i).support) : Set (originalPlane K)) :=
      congrArg (fun T : TopologicalSpace.Closeds Y => (T : Set Y))
        (Scheme.IdealSheafData.support_comap (∏ i, I i ^ n i) π)
    intro y hy
    have hPre : y ∈ π ⁻¹' (((∏ i, I i ^ n i).support) : Set (originalPlane K)) :=
      Eq.mp (congrArg (fun U : Set Y => y ∈ U) hs) hy
    have hx : π y ∈ (((∏ i, I i ^ n i).support) : Set (originalPlane K)) := hPre
    have hx' : π y ∈
        {x | ∃ i, n i ≠ 0 ∧ x ∈ Set.range (originalPointX₀ (a i) (b i))} :=
      original_weightedProduct_support_exact a b n ▸ hx
    obtain ⟨i, _, z, hz⟩ := hx'
    let t : (originalOpen K).toScheme := (originalX₀ChartIso K).inv ((affineSpecAt (a i) (b i)) z)
    have ht : originalPointX₀ (a i) (b i) z = (originalOpen K).ι t := by
      change (affineSpecAt (a i) (b i) ≫ parameterization K) z = _
      rw [parameterization_eq_inv_comp_ι, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    change π y ∈ originalOpen K
    exact Eq.mpr (congrArg (fun w : originalPlane K => w ∈ originalOpen K)
      (hz.symm.trans ht)) t.property
  have hB : (B.support : Set Y) ⊆ (W : Set Y) := by
    change (((∏ i, ((I i).comap π) ^ n i).support) : Set Y) ⊆ (W : Set Y)
    rw [EPI.SchemeWeightedIdealSupport.support_finset_product_powers
      (fun i => (I i).comap π) n Finset.univ]
    intro y hy
    obtain ⟨i, _, _, hi⟩ := hy
    exact original_fibre_kernel_support_in_X₀ π (a i) (b i) hi
  have hAB : A = B :=
    EPI.SchemeActualIdealEqualityOnSupportingOpen.idealSheaf_eq_of_support_and_affine_eq_on_open
      A B W hA hB (original_weighted_comap_ideal_on_X₀ π a b n)
  have hK (i : ι) : (e i).ker = (I i).comap π := by
    let _ : IsClosedImmersion (originalPointX₀ (a i) (b i)) :=
      originalPointX₀_isClosedImmersion _ _
    exact EPIPaperI.OpenIdealRestriction.cartesian_closed_fibre_ker π
      (originalPointX₀ (a i) (b i)) (e i) (k i) (hfibre i)
  have hNamed : (∏ i, (e i).ker ^ n i) = B :=
    Finset.prod_congr rfl (fun i _ =>
      congrArg (fun T : Y.IdealSheafData => T ^ n i) (hK i))
  exact hNamed.trans hAB.symm

end EPIPaperI.OriginalNamedFibreIdealProduct
