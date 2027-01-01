import BiranIINativeFiniteSchematicUnionHOne
import BiranIINativeUnionComponentHOneDimension
import BiranIINativeUnionThetaCokernelDimension

/-! Dimension of the actual finite closed-union H¹ short extension.
The existing true extension uses the literal Θ and native push-pull
component cohomology. The checked actual product equivalence suffices
for dimension transport; no equality with an independently inferred
outer component map is asserted. -/
namespace BiranII.NativeFiniteSchematicUnionHOneDimension
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeFiniteSchematicUnionLineRow BiranII.NativeSelectedClosedLineLinearEqualizer
open BiranII.NativeFiniteSchematicUnionHOne BiranII.NativeFiniteUnionComponentCohomology
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

attribute [local instance] nativeClosedIdealActualGround

theorem actual_native_union_Theta_HOne_finite_finrank
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    {ι : Type w} [Fintype ι] (I : X.IdealSheafData) (J : ι → X.IdealSheafData)
    (M : X.Modules)
    (hz : nativeUnionJointMap I J M ≫ nativeUnionDifferenceMap I J M = 0)
    (hS : (ShortComplex.mk (nativeUnionJointMap I J M) (nativeUnionDifferenceMap I J M) hz).ShortExact)
    (hZ : ∀ i, Subsingleton (Cohomology (nativeUnionSeam I J M i) 1))
    (hΓ : ∀ i, Module.Finite k (nativeClosedGlobalLine (I ⊔ J i) M))
    (hOld : Module.Finite k (Cohomology ((Scheme.Modules.pullback I.subschemeι).obj M) 1))
    (hInner : ∀ i, Module.Finite k
      (Cohomology ((Scheme.Modules.pullback (J i).subschemeι).obj M) 1)) :
    let Θ := nativeSelectedClosedLineDifference k I J M
    let C := (∀ i, nativeClosedGlobalLine (I ⊔ J i) M) ⧸ LinearMap.range Θ
    let old := Module.finrank k (Cohomology ((Scheme.Modules.pullback I.subschemeι).obj M) 1)
    let inner := ∑ i, Module.finrank k
      (Cohomology ((Scheme.Modules.pullback (J i).subschemeι).obj M) 1)
    Module.Finite k (Cohomology M 1) ∧
      Module.finrank k (Cohomology M 1) = Module.finrank k C + (old + inner) ∧
      Module.finrank k (Cohomology M 1) + Module.finrank k (LinearMap.range Θ) =
        (∑ i, Module.finrank k (nativeClosedGlobalLine (I ⊔ J i) M)) + (old + inner) := by
  intro Θ C old inner
  have hC := actual_native_union_Theta_cokernel_finite_finrank k I J M hΓ
  have hG := actual_native_union_component_HOne_finite_finrank k I J M hOld hInner
  have hEx := actual_native_union_Theta_HOne_short_extension k I J M hz hS hZ
  exact actual_linear_short_extension_dimension_of_rank_data k hEx hC hG

end
end BiranII.NativeFiniteSchematicUnionHOneDimension
