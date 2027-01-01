import AuditBiranIINativeUnionActualComponentCohomologyProductLiteral
import BiranIINativeLinearShortExtensionDimension

namespace BiranII.NativeFiniteSchematicUnionHOneDimension
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeFiniteSchematicUnionLineRow BiranII.NativeFiniteUnionComponentCohomology
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w
attribute [local instance] nativeClosedIdealActualGround

theorem actual_native_union_component_HOne_finite_finrank
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    {ι : Type w} [Fintype ι] (I : X.IdealSheafData) (J : ι → X.IdealSheafData)
    (M : X.Modules)
    (hOld : Module.Finite k (Cohomology ((Scheme.Modules.pullback I.subschemeι).obj M) 1))
    (hInner : ∀ i, Module.Finite k
      (Cohomology ((Scheme.Modules.pullback (J i).subschemeι).obj M) 1)) :
    Module.Finite k (∀ o : Option ι, Cohomology (nativeUnionComponent I J M o) 1) ∧
      Module.finrank k (∀ o : Option ι, Cohomology (nativeUnionComponent I J M o) 1) =
        Module.finrank k (Cohomology ((Scheme.Modules.pullback I.subschemeι).obj M) 1) +
          ∑ i, Module.finrank k (Cohomology ((Scheme.Modules.pullback (J i).subschemeι).obj M) 1) := by
  let E := AuditBiranIINativeUnionActualComponentCohomologyProductLiteral.literal_nativeUnionActualComponentCohomologyProductEquiv k I J M 1
  exact actual_linear_equiv_prod_pi_finite_finrank k E hOld hInner

end
end BiranII.NativeFiniteSchematicUnionHOneDimension
