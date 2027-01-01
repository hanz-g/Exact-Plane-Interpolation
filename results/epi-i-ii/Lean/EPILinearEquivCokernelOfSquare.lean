import Mathlib.LinearAlgebra.Quotient.Basic

/-! Perform quotient elaboration over fixed, abstract modules and then
specialize the whole equivalence, rather than recheck exact concrete
scheme module scalar instances inside the quotient type. -/
namespace EPILinearEquivCokernelOfSquare
set_option autoImplicit false
universe u
variable {R A B C D : Type u} [Ring R] [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup D] [Module R A] [Module R B] [Module R C] [Module R D]

abbrev linearCokernel (f : A →ₗ[R] B) := B ⧸ LinearMap.range f

theorem one_linear_square_maps_range (f : A →ₗ[R] B) (g : C →ₗ[R] D)
    (a : A ≃ₗ[R] C) (b : B ≃ₗ[R] D) (h : ∀ x, b (f x) = g (a x)) :
    (LinearMap.range f).map b.toLinearMap = LinearMap.range g := by
  ext t
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨a x, (h x).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := a.surjective y
    exact ⟨f x, ⟨x, rfl⟩, h x⟩

def linearCokernelEquivOfSquare (f : A →ₗ[R] B) (g : C →ₗ[R] D)
    (a : A ≃ₗ[R] C) (b : B ≃ₗ[R] D) (h : ∀ x, b (f x) = g (a x)) :
    linearCokernel f ≃ₗ[R] linearCokernel g :=
  Submodule.Quotient.equiv (LinearMap.range f) (LinearMap.range g) b
    (one_linear_square_maps_range f g a b h)

end EPILinearEquivCokernelOfSquare
