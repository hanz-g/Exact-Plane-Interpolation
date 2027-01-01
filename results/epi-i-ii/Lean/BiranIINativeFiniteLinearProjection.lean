import Mathlib.LinearAlgebra.Pi
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! Pure finite linear projection matrix calculation, separated from the native cohomology
carriers. The following actual native biproduct realizes all three identities; no extra
hypothesis survives on the actual cohomology product theorem. -/
namespace BiranII.NativeFiniteLinearProjection
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u v w z
variable (k : Type u) [CommRing k] (A : Type v) [AddCommGroup A] [Module k A]
  {ι : Type w} [Fintype ι] (V : ι → Type z)
  [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
  (p : ∀ j, A →ₗ[k] V j) (i : ∀ j, V j →ₗ[k] A)
  (hSame : ∀ j, (p j).comp (i j) = LinearMap.id)
  (hOther : ∀ j l, l ≠ j → (p j).comp (i l) = 0)
  (hTotal : (∑ j, (i j).comp (p j)) = LinearMap.id)

def finiteLinearProjectionEquiv : A ≃ₗ[k] ∀ j, V j := by
  classical
  exact LinearEquiv.ofLinearMap
    (LinearMap.pi p)
    (∑ j, (i j).comp (LinearMap.proj j))
    (LinearMap.ext fun v ↦ funext fun j ↦ by
      simp only [LinearMap.comp_apply,LinearMap.pi_apply,LinearMap.sum_apply,
        LinearMap.proj_apply,LinearMap.id_apply]
      rw [map_sum,Finset.sum_eq_single j]
      · rw [← LinearMap.comp_apply,hSame j,LinearMap.id_apply]
      · intro l _ hlj
        rw [← LinearMap.comp_apply,hOther j l hlj,LinearMap.zero_apply]
      · simp)
    (LinearMap.ext fun x ↦ by
      simpa only [LinearMap.comp_apply,LinearMap.pi_apply,LinearMap.sum_apply,
        LinearMap.proj_apply,LinearMap.id_apply] using LinearMap.congr_fun hTotal x)

theorem finite_linear_projection_equiv_value (x : A) (j : ι) :
    finiteLinearProjectionEquiv k A V p i hSame hOther hTotal x j = p j x := rfl
end
end BiranII.NativeFiniteLinearProjection
