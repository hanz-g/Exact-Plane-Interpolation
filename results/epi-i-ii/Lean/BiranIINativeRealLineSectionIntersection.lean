import BiranIINativeRealWeilIntersection
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.CartierDivisor.Effectivity

/-! The section of the actual line bundle is tested against the real
extension of its native Chow intersection form, not against a formal
numerical cone. Its nonzero section produces the actual effective zero
divisor. The native real Weil positivity theorem then proves both the
effective-class assertion used for the original nef criterion and the
empty range of q:13 when the intersection is negative. -/
namespace BiranII.NativeRealLineSectionIntersection
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeRealWeilIntersection
open Scheme.Modules
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [X.IsProjectiveOver k] [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

theorem actual_native_real_line_section_intersection_nonnegative
    (hdim : topologicalKrullDim X ≤ 2)
    (N : ℝ ⊗[ℤ] Additive (LineBundleClass X))
    (M : InvertibleSheaf X)
    (hnef : ∀ η : CodimensionOnePoint X,
      0 ≤ ((classIntersectionForm k hdim).baseChange ℝ) N
        ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η)))
    (s : Γ(M.obj,⊤)) (hs : s ≠ 0) :
    0 ≤ ((classIntersectionForm k hdim).baseChange ℝ) N
      ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (mk M)) := by
  let _ : IsNormalScheme X := IsNormalScheme.of_uniqueFactorizationMonoid_stalk
  let hJ := M.isEffectiveCartier_zeroIdealSheaf hs
  let C := hJ.toCartierDivisor
  let D := C.toWeilDivisor
  have hC : C.toLineBundleClass = mk M :=
    hJ.toLineBundleClass_toCartierDivisor.trans
      ((congrArg Inv.inv (M.mk_toInvertibleSheaf_zeroIdealSheaf hs)).trans (inv_inv _))
  have hD : 0 ≤ D :=
    (Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_nonneg C).mp
      hJ.isEffective_toCartierDivisor
  have hWeil : Scheme.CartierDivisor.weilToLineBundleClassHom X D = Additive.ofMul (mk M) :=
    (Scheme.CartierDivisor.weilToLineBundleClassHom_toWeilDivisor C).trans
      (congrArg Additive.ofMul hC)
  have h := actual_native_real_effective_weil_intersection_nonnegative k hdim N D hnef hD
  rw [hWeil] at h
  exact h

theorem actual_native_real_negative_line_intersection_no_sections
    (hdim : topologicalKrullDim X ≤ 2)
    (N : ℝ ⊗[ℤ] Additive (LineBundleClass X))
    (M : InvertibleSheaf X)
    (hnef : ∀ η : CodimensionOnePoint X,
      0 ≤ ((classIntersectionForm k hdim).baseChange ℝ) N
        ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η)))
    (hneg : ((classIntersectionForm k hdim).baseChange ℝ) N
      ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (mk M)) < 0) :
    Subsingleton Γ(M.obj,⊤) := by
  have hzero (s : Γ(M.obj,⊤)) : s = 0 := by
    by_contra hs
    exact hneg.not_ge (actual_native_real_line_section_intersection_nonnegative k hdim N M hnef s hs)
  exact ⟨fun s t => (hzero s).trans (hzero t).symm⟩

end
end BiranII.NativeRealLineSectionIntersection
