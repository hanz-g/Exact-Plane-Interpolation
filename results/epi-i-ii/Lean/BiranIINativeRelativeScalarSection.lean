import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! Arbitrary scalar extension of the actual centered section retraction.
Right exactness of tensoring the original surjective retraction gives
the scheme-theoretic kernel, with no assumption on the coefficient map. -/
namespace BiranII.NativeRelativeScalarSection
open MvPolynomial
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
universe u
variable {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A]

def nativeRelativeScalarSectionRetraction (rho : A →ₐ[R] R) : S ⊗[R] A →ₐ[S] S :=
  (Algebra.TensorProduct.rid R S S).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id S S) rho)

def nativeRelativeScalarSectionCoordinates
    (coord : MvPolynomial (Fin 2) R →ₐ[R] A) :
    MvPolynomial (Fin 2) S →ₐ[S] S ⊗[R] A :=
  (Algebra.TensorProduct.map (AlgHom.id S S) coord).comp
    (MvPolynomial.algebraTensorAlgEquiv R S).symm.toAlgHom

theorem actual_native_relative_scalar_section_retraction_tmul
    (rho : A →ₐ[R] R) (z : S) (a : A) :
    nativeRelativeScalarSectionRetraction (S := S) rho (z ⊗ₜ[R] a) = rho a • z := by
  simp only [nativeRelativeScalarSectionRetraction, AlgHom.comp_apply,
    AlgEquiv.toAlgHom_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Algebra.TensorProduct.rid_tmul]

theorem actual_native_relative_scalar_section_coordinates_X
    (coord : MvPolynomial (Fin 2) R →ₐ[R] A) (i : Fin 2) :
    nativeRelativeScalarSectionCoordinates (S := S) coord (MvPolynomial.X i) =
      (1 : S) ⊗ₜ[R] coord (MvPolynomial.X i) := by
  simp only [nativeRelativeScalarSectionCoordinates, AlgHom.comp_apply,
    AlgEquiv.toAlgHom_apply, MvPolynomial.algebraTensorAlgEquiv_symm_X,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

theorem actual_native_relative_scalar_section_kernel
    (rho : A →ₐ[R] R) :
    RingHom.ker (nativeRelativeScalarSectionRetraction (S := S) rho).toRingHom =
      (RingHom.ker rho.toRingHom).map
        (Algebra.TensorProduct.includeRightRingHom : A →+* S ⊗[R] A) := by
  let e : S ⊗[R] R ≃ₐ[S] S := Algebra.TensorProduct.rid R S S
  let f : S ⊗[R] A →+* S ⊗[R] R :=
    (Algebra.TensorProduct.map (AlgHom.id R S) rho).toRingHom
  have hMap : (Algebra.TensorProduct.map (AlgHom.id S S) rho).toRingHom = f := by
    apply RingHom.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul z a =>
      change Algebra.TensorProduct.map (AlgHom.id S S) rho (z ⊗ₜ[R] a) =
        Algebra.TensorProduct.map (AlgHom.id R S) rho (z ⊗ₜ[R] a)
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    | add t v ht hv =>
      exact (map_add _ t v).trans ((congrArg₂ (fun x y => x + y) ht hv).trans (map_add f t v).symm)
  have hRho : Function.Surjective rho := fun r =>
    ⟨algebraMap R A r, rho.commutes r⟩
  change RingHom.ker (e.toRingEquiv.toRingHom.comp
    (Algebra.TensorProduct.map (AlgHom.id S S) rho).toRingHom) = _
  calc
    _ = RingHom.ker (Algebra.TensorProduct.map (AlgHom.id S S) rho).toRingHom :=
      RingHom.ker_comp_of_injective (f := e.toRingEquiv.toRingHom)
        (Algebra.TensorProduct.map (AlgHom.id S S) rho).toRingHom e.toRingEquiv.injective
    _ = RingHom.ker f := congrArg RingHom.ker hMap
    _ = _ := Algebra.TensorProduct.lTensor_ker (A := S) rho hRho

theorem actual_native_relative_scalar_centered_section_kernel
    (coord : MvPolynomial (Fin 2) R →ₐ[R] A) (rho : A →ₐ[R] R)
    (hKer : RingHom.ker rho.toRingHom =
      Ideal.span (Set.range (fun i : Fin 2 => coord (MvPolynomial.X i)))) :
    RingHom.ker (nativeRelativeScalarSectionRetraction (S := S) rho).toRingHom =
      Ideal.span (Set.range (fun i : Fin 2 =>
        nativeRelativeScalarSectionCoordinates (S := S) coord (MvPolynomial.X i))) := by
  let f : A →+* S ⊗[R] A := Algebra.TensorProduct.includeRightRingHom
  have hImg : f '' Set.range (fun i : Fin 2 => coord (MvPolynomial.X i)) =
      Set.range (fun i : Fin 2 =>
        nativeRelativeScalarSectionCoordinates (S := S) coord (MvPolynomial.X i)) := by
    ext z
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, actual_native_relative_scalar_section_coordinates_X coord i⟩
    · rintro ⟨i, rfl⟩
      exact ⟨coord (MvPolynomial.X i), ⟨i, rfl⟩,
        (actual_native_relative_scalar_section_coordinates_X coord i).symm⟩
  calc
    _ = (RingHom.ker rho.toRingHom).map f :=
      actual_native_relative_scalar_section_kernel rho
    _ = Ideal.span (f '' Set.range (fun i : Fin 2 => coord (MvPolynomial.X i))) := by
      rw [hKer, Ideal.map_span]
    _ = _ := congrArg Ideal.span hImg

end
end BiranII.NativeRelativeScalarSection
