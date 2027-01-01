import EPIPaperICriticalProperRelativeProjectiveMarks
import EPIPaperICriticalActualRelativeReesSecondWeightedSheaf
import EPIPaperIOpenIdealRestriction

/-! On the affine relative Rees component, the pullback of the weighted ideal from the ambient
projective plane agrees as an ideal sheaf with the chart construction. The map over the affine
component is an explicit hypothesis. -/
namespace EPIPaperI.CriticalProperRelativeWeightedPullback
open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open EPIPaperI.CriticalProperRelativeProjectiveMarks
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualRelativeReesSecondOpenChart
open EPIPaperI.CriticalActualRelativeReesSecondAmbientPolynomial
open EPIPaperI.CriticalActualRelativeReesSecondWeightedSheaf
open scoped AlgebraicGeometry BigOperators

set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable {k : Type u} [Field k]

def originalProjectiveWeightedBase (p : Marks k) (n : Fin 10 → ℕ) :
    (Proj (planeGrading (Base k))).IdealSheafData :=
  ∏ i : Fin 10, (originalProjectiveMark p i).ker ^ n i

def originalAffineWeightedBase (p : Marks k) (n : Fin 10 → ℕ) :
    (AffinePlane (Base k)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    ((∏ i : Fin 10, mark p i ^ n i).map (Scheme.ΓSpecIso (CommRingCat.of (Plane k))).inv.hom)

theorem original_projective_weighted_base_on_same_X0 (p : Marks k) (n : Fin 10 → ℕ) :
    (originalProjectiveWeightedBase p n).comap (xZeroParameterization (Base k)) =
      originalAffineWeightedBase p n := by
  let j := xZeroParameterization (Base k)
  let _ : IsOpenImmersion j := xZeroParameterization_isOpenImmersion (Base k)
  let e := (Scheme.ΓSpecIso (CommRingCat.of (Plane k))).inv.hom
  let K : Fin 10 → Ideal (Plane k) := mark p
  have hrestrict :=
    EPIPaperI.OpenIdealRestriction.comap_finset_product_powers j Finset.univ
      (fun i : Fin 10 ↦ (originalProjectiveMark p i).ker) n
  have hmap : (∏ i : Fin 10, K i ^ n i).map e = ∏ i : Fin 10, (K i).map e ^ n i := by
    change Ideal.mapHom e (∏ i : Fin 10, K i ^ n i) =
      ∏ i : Fin 10, Ideal.mapHom e (K i) ^ n i
    rw [map_prod]
    exact Finset.prod_congr rfl (fun i _ ↦ map_pow (Ideal.mapHom e) (K i) (n i))
  have hbase : originalAffineWeightedBase p n =
      ∏ i : Fin 10, (Scheme.IdealSheafData.ofIdealTop ((K i).map e)) ^ n i := by
    unfold originalAffineWeightedBase
    change Scheme.IdealSheafData.ofIdealTop ((∏ i : Fin 10, K i ^ n i).map e) = _
    rw [hmap, Scheme.IdealSheafData.ofIdealTop_prod]
    exact Finset.prod_congr rfl (fun i _ ↦ Scheme.IdealSheafData.ofIdealTop_pow ((K i).map e) (n i))
  exact hrestrict.trans ((Finset.prod_congr rfl fun i _ ↦
    congrArg (fun I : (AffinePlane (Base k)).IdealSheafData ↦ I ^ n i)
      (original_projective_mark_ideal_on_actual_X0 p i)).trans hbase.symm)

theorem original_second_weighted_ideal_from_proper_left_arm
    {Y : Scheme.{u}} (π : Y ⟶ Proj (planeGrading (Base k)))
    (p : Marks k) (n : Fin 10 → ℕ) (j : OriginalReesSecond p ⟶ Y)
    (h : j ≫ π = originalReesSecondToPlane p ≫ xZeroParameterization (Base k)) :
    ((originalProjectiveWeightedBase p n).comap π).comap j = originalSecondWeightedSheaf p n := by
  rw [← Scheme.IdealSheafData.comap_comp, h, Scheme.IdealSheafData.comap_comp,
    original_projective_weighted_base_on_same_X0]
  rfl

theorem original_second_weighted_inclusion_from_proper_left_arm
    {Y : Scheme.{u}} (π : Y ⟶ Proj (planeGrading (Base k)))
    (p : Marks k) (n : Fin 10 → ℕ) (j : OriginalReesSecond p ⟶ Y)
    (h : j ≫ π = originalReesSecondToPlane p ≫ xZeroParameterization (Base k)) :
    Set.range (Scheme.Modules.Hom.app (((originalProjectiveWeightedBase p n).comap π).comap j).sheafι ⊤) =
      ((originalSecondWeightedSheaf p n).sections ⊤ : Set Γ(OriginalReesSecond p, ⊤)) := by
  rw [Scheme.IdealSheafData.range_sheafι_app, original_second_weighted_ideal_from_proper_left_arm π p n j h]

end
end EPIPaperI.CriticalProperRelativeWeightedPullback
