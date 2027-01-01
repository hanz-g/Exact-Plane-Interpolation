import EPILinearEquivCokernelOfSquare

/-! Genuine linear kernel transport through the same commutative
square used by the exact cokernel transport, with the very same
linear source/target isomorphisms. -/
namespace BiranII.NativeLinearKernelCokernelSquare
open EPILinearEquivCokernelOfSquare
set_option autoImplicit false
noncomputable section
universe u v w x y

def nativeLinearKernelEquivOfSquare
    {k : Type u} [Ring k] {A : Type v} {B : Type w} {C : Type x} {D : Type y}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [Module k A] [Module k B] [Module k C] [Module k D]
    (f : A →ₗ[k] B) (g : C →ₗ[k] D) (eA : A ≃ₗ[k] C) (eB : B ≃ₗ[k] D)
    (h : ∀ a, eB (f a) = g (eA a)) : LinearMap.ker f ≃ₗ[k] LinearMap.ker g := by
  let l : LinearMap.ker f →ₗ[k] LinearMap.ker g :=
    (eA.toLinearMap.comp (LinearMap.ker f).subtype).codRestrict (LinearMap.ker g) (by
      intro a
      have ha : f a.val = 0 := LinearMap.mem_ker.mp a.property
      exact LinearMap.mem_ker.mpr ((h a.val).symm.trans ((congrArg eB ha).trans (map_zero eB))))
  have hl : Function.Bijective l := by
    constructor
    · intro a b he
      exact Subtype.ext (eA.injective (congrArg Subtype.val he))
    · intro c
      obtain ⟨a,ha⟩ := eA.surjective c.val
      have hc : g c.val = 0 := LinearMap.mem_ker.mp c.property
      have hz : eB (f a) = 0 := (h a).trans ((congrArg g ha).trans hc)
      let a' : LinearMap.ker f := ⟨a,LinearMap.mem_ker.mpr (eB.injective (hz.trans (map_zero eB).symm))⟩
      exact ⟨a',Subtype.ext ha⟩
  exact LinearEquiv.ofBijective l hl

theorem actual_native_linear_kernel_square
    {k : Type u} [Ring k] {A : Type v} {B : Type w} {C : Type x} {D : Type y}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [Module k A] [Module k B] [Module k C] [Module k D]
    (f : A →ₗ[k] B) (g : C →ₗ[k] D) (eA : A ≃ₗ[k] C) (eB : B ≃ₗ[k] D)
    (h : ∀ a, eB (f a) = g (eA a)) (s : LinearMap.ker f) :
    (nativeLinearKernelEquivOfSquare f g eA eB h s).val = eA s.val := rfl

end
end BiranII.NativeLinearKernelCokernelSquare
