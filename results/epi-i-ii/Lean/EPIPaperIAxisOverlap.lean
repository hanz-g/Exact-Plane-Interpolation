import EPIPaperIIndividualExceptional

/-! Compute the overlap on the ordinary blowup at a point from the two true Rees charts. -/
namespace EPI.Incidence.Coble.MarkLine
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]

open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.RadialChart EPI.Incidence.Coble.PlaneBlowup
open MvPolynomial
attribute [local instance 2100] Field.toCommRing
variable {U : Ten → Fin 2 → K} {j : Ten}
variable (d : Separated U) (L : ProjectiveMarks.Window U j) (i : Fin 2)

open EPI.Incidence.Coble.ModifiedChart

theorem ratio (K : Type u) [Field K] :
    polynomial K 0 (rawRatio (origin K) (X 0) (axis_mem K 1)) = X 1 := by
  apply mul_left_cancel₀ (X_ne_zero (R:=K) (0 : Fin 2))
  have h := congrArg (polynomial K 0) (native_coord (origin K) (X 0) (axis_mem K 1))
  rw [map_mul] at h
  change polynomial K 0 (algebraMap _ (AxisRing K 0) (X 0 : Polys K)) * _ =
    polynomial K 0 (algebraMap _ (AxisRing K 0) (X (0 : Fin 2).rev : Polys K)) at h
  rw [on_pivot,on_other] at h
  exact h

theorem overlap (K : Type u) [Field K] :
    RadialChart.chart K 0 ⁻¹ᵁ (RadialChart.chart K 1).opensRange =
      (PrimeSpectrum.basicOpen (X 1 : Polys K) : (SpecOf (Polys K)).Opens) := by
  let f := (Copies.specIso (polynomial K 0).toRingEquiv).hom
  have a : axis K 0 ⁻¹ᵁ (axis K 1).opensRange =
      (PrimeSpectrum.basicOpen (rawRatio (origin K) (X 0) (axis_mem K 1)) :
        (SpecOf (AxisRing K 0)).Opens) := native_overlap (axis_mem K 0) (axis_mem K 1)
  have b : RadialChart.chart K 0 ⁻¹ᵁ (RadialChart.chart K 1).opensRange =
      f ⁻¹ᵁ (axis K 0 ⁻¹ᵁ (axis K 1).opensRange) := by
    unfold RadialChart.chart
    rw [Scheme.Hom.opensRange_comp_of_isIso]
    ext x
    change (∃ y, (reesIso (origin K)).hom (axis K 1 y) =
      (reesIso (origin K)).hom (axis K 0 (f x))) ↔ ∃ y, axis K 1 y = axis K 0 (f x)
    exact exists_congr fun _ => ⟨fun h =>
      (reesIso (origin K)).hom.homeomorph.injective h,fun h => congrArg (reesIso (origin K)).hom h⟩
  rw [b,a]
  change Spec.map (CommRingCat.ofHom (polynomial K 0).toRingEquiv.toRingHom) ⁻¹ᵁ _ = _
  rw [SpecMap_preimage_basicOpen]
  exact congrArg PrimeSpectrum.basicOpen (ratio K)

end
end EPI.Incidence.Coble.MarkLine
