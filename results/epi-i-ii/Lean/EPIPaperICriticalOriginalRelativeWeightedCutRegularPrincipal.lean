import EPIPaperICriticalOriginalRelativeAffineWeightedTopSections
import EPIPaperICriticalActualRelativeReesCutRange

/-! Keep the original full-DVR weighted ideal and actual marked Rees charts.
On each actual separator cut the true generator is regular, including zero
weights. This gives the affine local input for the Cartier comparison without
asserting the global named divisor is already identified. -/
namespace EPIPaperI.CriticalOriginalRelativeWeightedCutRegularPrincipal
open AlgebraicGeometry CategoryTheory MvPolynomial
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualRelativeReesCutRange
open EPIPaperI.CriticalRelativeReesModelToCut
open EPIPaperI.CriticalRelativeReesCutToModel
open EPIPaperI.CriticalActualRelativeReesSectionDomain
open EPIPaperI.CriticalActualRelativeReesCutWeightedIdeal
open EPIPaperI.CriticalOriginalRelativeAffineWeightedTopSections
open scoped AlgebraicGeometry BigOperators

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

theorem original_full_DVR_cut_axis_ne_zero (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2) :
    cutCoeff p i a (axis p i a) ≠ 0 := by
  intro hz
  have ho := congrArg (cutToModel p hp i a) hz
  rw [cutToModel_base, modelBase_axis_image, ite_eq_left rfl, map_zero] at ho
  exact modelU_ne p hp i a ho

private theorem original_full_DVR_cut_isDomain (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2) :
    IsDomain (Cut p i a) := by
  let _ : IsDomain (Model p i a) := Localization.Away.isDomain (modelSeparator_ne p hp i a)
  let _ : Nontrivial (Cut p i a) := (cutToModel p hp i a).domain_nontrivial
  let _ : Nonempty (Spec (CommRingCat.of (Cut p i a))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum (Cut p i a)))
  let _ : IsIntegral (Proj (reesAlgebra.grade (center p))) :=
    original_relative_rees_isIntegral p
  exact (affine_isIntegral_iff (CommRingCat.of (Cut p i a))).mp
    (isIntegral_of_isOpenImmersion (cutInclusion p i a))

theorem original_full_DVR_weighted_cut_regular_principal (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2)
    (n : Fin 10 → ℕ) :
    IsRegular (cutCoeff p i a (axis p i a) ^ n i) ∧
      (originalAffineReesWeightedIdeal p n).comap (cutInclusion p i a) =
        Scheme.IdealSheafData.ofIdealTop
          (Ideal.span (Set.singleton (((Scheme.ΓSpecIso (CommRingCat.of (Cut p i a))).inv.hom)
            (cutCoeff p i a (axis p i a) ^ n i)))) := by
  constructor
  · let _ : IsDomain (Cut p i a) := original_full_DVR_cut_isDomain p hp i a
    exact isRegular_iff_ne_zero.mpr (pow_ne_zero _ (original_full_DVR_cut_axis_ne_zero p hp i a))
  · unfold originalAffineReesWeightedIdeal
    rw [← Scheme.IdealSheafData.comap_comp, cutInclusion_projection,
      Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv]
    refine (congrArg (fun J : Ideal (Cut p i a) =>
      Scheme.IdealSheafData.ofIdealTop
        (J.map (Scheme.ΓSpecIso (CommRingCat.of (Cut p i a))).inv.hom))
      (original_cut_weighted_product_principal p i a n)).trans ?_
    rw [Ideal.map_span, Set.image_singleton]
    rfl

end
end EPIPaperI.CriticalOriginalRelativeWeightedCutRegularPrincipal
