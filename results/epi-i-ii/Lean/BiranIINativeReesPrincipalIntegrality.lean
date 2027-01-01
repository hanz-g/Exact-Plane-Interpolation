import BiranIINativeNonzeroReesOffCenter
import Mathlib.RingTheory.Localization.Away.Basic

/-! A nonempty principal refinement of an actual selected integral affine
preserves the same graph generators and nonzero centre, hence the real
localized marked Rees Proj is integral. -/
namespace BiranII.NativeReesPrincipalIntegrality
open AlgebraicGeometry reesAlgebra
open BiranII.NativeNonzeroReesOffCenter
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
theorem actual_native_rees_principal_integral
    {A : Type u} [CommRing A] [IsDomain A] (J : Ideal A)
    (g : A) (hg : g ≠ 0) (a : A) (ha : a ∈ J) (ha₀ : a ≠ 0) :
    IsIntegral (Proj (grade (J.map (algebraMap A (Localization.Away g))))) := by
  let B := Localization.Away g
  let _ : IsDomain B := Localization.Away.isDomain hg
  let f : A →+* B := algebraMap A B
  have hf : Function.Injective f :=
    IsLocalization.injective (S := B) (powers_le_nonZeroDivisors_of_noZeroDivisors hg)
  have hy : f a ∈ J.map f := Ideal.mem_map_of_mem f ha
  have hy₀ : f a ≠ 0 := fun h => ha₀ (hf (h.trans (map_zero f).symm))
  exact actual_nonzero_native_rees_proj_integral (J.map f) (f a) hy hy₀

theorem actual_native_rees_principal_pivots
    {A : Type u} [CommRing A] (J : Ideal A)
    (g a b : A) (hJ : Ideal.span ({a,b} : Set A) = J) :
    Ideal.span ({algebraMap A (Localization.Away g) a,
      algebraMap A (Localization.Away g) b} : Set (Localization.Away g)) =
      J.map (algebraMap A (Localization.Away g)) := by
  rw [← hJ, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]

end
end BiranII.NativeReesPrincipalIntegrality
