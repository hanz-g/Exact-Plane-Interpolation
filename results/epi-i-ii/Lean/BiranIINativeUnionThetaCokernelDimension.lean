import BiranIINativeSelectedClosedLineLinearEqualizer
import BiranIINativeLinearShortExtensionDimension

namespace BiranII.NativeFiniteSchematicUnionHOneDimension
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeSelectedClosedLineLinearEqualizer
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_union_Theta_cokernel_finite_finrank
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    {ι : Type w} [Fintype ι] (I : X.IdealSheafData) (J : ι → X.IdealSheafData)
    (M : X.Modules)
    (hΓ : ∀ i, Module.Finite k (nativeClosedGlobalLine (I ⊔ J i) M)) :
    Module.Finite k ((∀ i, nativeClosedGlobalLine (I ⊔ J i) M) ⧸
      LinearMap.range (nativeSelectedClosedLineDifference k I J M)) ∧
    Module.finrank k ((∀ i, nativeClosedGlobalLine (I ⊔ J i) M) ⧸
      LinearMap.range (nativeSelectedClosedLineDifference k I J M)) +
      Module.finrank k (LinearMap.range (nativeSelectedClosedLineDifference k I J M)) =
        ∑ i, Module.finrank k (nativeClosedGlobalLine (I ⊔ J i) M) :=
  actual_linear_cokernel_pi_finite_finrank k (nativeSelectedClosedLineDifference k I J M) hΓ

end
end BiranII.NativeFiniteSchematicUnionHOneDimension
