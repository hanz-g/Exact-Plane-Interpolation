import EPIPaperICriticalOriginalProperRelativeWeightedClosedHomogeneousScalar

/-! Ordinary structural sections of the same marked closed subscheme, via
the two already equal arrows to the original plane. No module-mate transport. -/
namespace EPIPaperI.CriticalOriginalRelativeClosedStructuralComposite
open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport
open EPIPaperI.CriticalOriginalProperRelativeWeightedNativeClosedFrameMate
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedHomogeneousScalar
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- All scalar coefficients, not only the homogeneous X₀^D coefficient 1. -/
theorem actual_original_closed_X0_structure_ring_composite (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) :
    let U := XZeroOpen (Base k)
    let π := originalRelativeTwoOpenProjection p hp
    let i := (actualWeightedOnProperRelative p hp n).subschemeι
    let f := original_weighted_closed_factors_to_X0 p hp n
    π.app U ≫ i.appLE (π ⁻¹ᵁ U) ⊤
        (original_proper_full_DVR_weighted_closed_preimage_X0_top p hp n).ge =
      U.ι.app U ≫ f.appLE (U.ι ⁻¹ᵁ U) ⊤
        (original_closed_X0_factor_preimage_top p hp n).ge := by
  let U := XZeroOpen (Base k)
  let π := originalRelativeTwoOpenProjection p hp
  let J := actualWeightedOnProperRelative p hp n
  let Z := J.subscheme
  let i := J.subschemeι
  let f := original_weighted_closed_factors_to_X0 p hp n
  let hA : (⊤ : Z.Opens) ≤ i ⁻¹ᵁ (π ⁻¹ᵁ U) :=
    (original_proper_full_DVR_weighted_closed_preimage_X0_top p hp n).ge
  let hC : (⊤ : Z.Opens) ≤ f ⁻¹ᵁ (U.ι ⁻¹ᵁ U) :=
    (original_closed_X0_factor_preimage_top p hp n).ge
  have h : i ≫ π = f ≫ U.ι := (original_weighted_closed_factors_to_X0_comp p hp n).symm
  exact (Scheme.Hom.comp_appLE i π U ⊤ hA).symm.trans
    ((Scheme.Hom.congr_appLE _ h U ⊤ hA hC).trans (Scheme.Hom.comp_appLE f U.ι U ⊤ hC))

theorem actual_original_closed_via_upstairs_homogeneous_scalar (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ)
    {D : ℕ} (H : planeGrading (Base k) D) :
    let U := XZeroOpen (Base k)
    let π := originalRelativeTwoOpenProjection p hp
    let i := (actualWeightedOnProperRelative p hp n).subschemeι
    (i.appLE (π ⁻¹ᵁ U) ⊤ (original_proper_full_DVR_weighted_closed_preimage_X0_top p hp n).ge).hom
      ((π.app U).hom (xZeroScalar (Base k) H)) =
      actual_original_closed_homogeneous_scalar p hp n H := by
  let U := XZeroOpen (Base k)
  let Z := (actualWeightedOnProperRelative p hp n).subscheme
  exact congrArg (fun a : Γ(Proj (planeGrading (Base k)), U) ⟶ Γ(Z, ⊤) =>
    a.hom (xZeroScalar (Base k) H)) (actual_original_closed_X0_structure_ring_composite p hp n)

end
end EPIPaperI.CriticalOriginalRelativeClosedStructuralComposite
