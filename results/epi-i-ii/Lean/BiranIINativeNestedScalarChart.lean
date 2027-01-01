import BiranIINativeRelativeScalarSection
import Mathlib.RingTheory.TensorProduct.Maps

/-! The chosen model chart is retained under enlargement of the countable
base field. The canonical tensor comparison, not a replacement of the
chart, preserves both actual coordinate functions and its section
retraction. -/
namespace BiranII.NativeNestedScalarChart
open BiranII.NativeRelativeScalarSection
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
universe u
variable (R S K A : Type u) [CommRing R] [CommRing S] [CommRing K] [CommRing A]
  [Algebra R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K] [Algebra R A]

theorem actual_native_nested_scalar_chart_coordinates
    (coord : MvPolynomial (Fin 2) R →ₐ[R] A) :
    let e := Algebra.TensorProduct.cancelBaseChange R S K K A
    e.toAlgHom.comp
      (nativeRelativeScalarSectionCoordinates (S := K)
        (nativeRelativeScalarSectionCoordinates (S := S) coord)) =
      nativeRelativeScalarSectionCoordinates (S := K) coord := by
  intro e
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    actual_native_relative_scalar_section_coordinates_X]
  exact (Algebra.TensorProduct.cancelBaseChange_tmul R S K K A
    (1 : K) (1 : S) (coord (MvPolynomial.X i))).trans
    (congrArg (fun x : K => x ⊗ₜ[R] coord (MvPolynomial.X i)) (one_smul S (1 : K)))

theorem actual_native_nested_scalar_chart_retraction
    (ρ : A →ₐ[R] R) :
    let e := Algebra.TensorProduct.cancelBaseChange R S K K A
    (nativeRelativeScalarSectionRetraction (S := K) ρ).comp e.toAlgHom =
      nativeRelativeScalarSectionRetraction (S := K)
        (nativeRelativeScalarSectionRetraction (S := S) ρ) := by
  intro e
  let ρD := nativeRelativeScalarSectionRetraction (S := K) ρ
  let ρN := nativeRelativeScalarSectionRetraction (S := K)
    (nativeRelativeScalarSectionRetraction (S := S) ρ)
  have h : ρN.comp e.symm.toAlgHom = ρD := by
    apply Algebra.TensorProduct.ext'
    intro z a
    change ρN (e.symm (z ⊗ₜ[R] a)) = ρD (z ⊗ₜ[R] a)
    rw [Algebra.TensorProduct.cancelBaseChange_symm_tmul]
    change nativeRelativeScalarSectionRetraction (S := K)
      (nativeRelativeScalarSectionRetraction (S := S) ρ)
        (z ⊗ₜ[S] ((1 : S) ⊗ₜ[R] a)) =
      nativeRelativeScalarSectionRetraction (S := K) ρ (z ⊗ₜ[R] a)
    simp only [actual_native_relative_scalar_section_retraction_tmul,
      Algebra.smul_def, mul_one]
    rw [IsScalarTower.algebraMap_eq R S K, RingHom.comp_apply]
  apply AlgHom.ext
  intro x
  have hx := congrArg (fun f : K ⊗[R] A →ₐ[K] K => f (e x)) h
  simpa only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    AlgEquiv.symm_apply_apply] using hx.symm

end
end BiranII.NativeNestedScalarChart
