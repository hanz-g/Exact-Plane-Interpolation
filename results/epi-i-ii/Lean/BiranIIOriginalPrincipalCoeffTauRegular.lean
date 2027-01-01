import BiranIIOriginalPrincipalRatioGraph
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.TorsionFree

/-! The actual Γ-map of the same affine base open preserves the regular
original parameter. This is the open base change, not the closed cut. -/
namespace BiranII.OriginalPrincipalCoeffTauRegular
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalPrincipalRatioGraph
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

variable {R : Type u} [CommRing R]

theorem actual_original_parameter_regular_on_affine_base_open
    (D : (Spec (CommRingCat.of R)).Opens) [IsAffine D.toScheme] (t : R) (ht : IsLeftRegular t) :
    let C : CommRingCat.{u} := Γ(D.toScheme, ⊤)
    let uD : R →+* C := (originalPrincipalRatioCoeff D).hom
    IsLeftRegular (uD t) := by
  intro C uD
  let _ : Algebra R C := uD.toAlgebra
  have hf : Flat (Spec.map (originalPrincipalRatioCoeff D)) := by
    rw [actual_original_principal_ratio_coeff_readback D]
    infer_instance
  have hfRing : uD.Flat := Flat.SpecMap_iff.mp hf
  let _ : Module.Flat R C := RingHom.flat_algebraMap_iff.mp hfRing
  have hreg : IsRegular t := (Commute.isRegular_iff (Commute.all _)).mpr ht
  have hsmul : IsSMulRegular C t := Module.Flat.isSMulRegular_of_isRegular hreg
  change Function.Injective (fun x : C => uD t * x)
  simpa only [IsSMulRegular, Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hsmul

end
end BiranII.OriginalPrincipalCoeffTauRegular
