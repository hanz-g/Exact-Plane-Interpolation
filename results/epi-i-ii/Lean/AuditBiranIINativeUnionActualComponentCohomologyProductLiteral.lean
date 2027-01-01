import BiranIINativeUnionActualComponentCohomologyProduct
namespace AuditBiranIINativeUnionActualComponentCohomologyProductLiteral
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeFiniteSchematicUnionLineRow BiranII.NativeFiniteUnionComponentCohomology
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
attribute [local instance] nativeClosedIdealActualGround
def literal_nativeUnionActualComponentCohomologyProductEquiv
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    {ι : Type w} [Finite ι] (I : X.IdealSheafData) (J : ι → X.IdealSheafData) (M : X.Modules)
    (d : ℕ) :
    (∀ o : Option ι, Cohomology (nativeUnionComponent I J M o) d) ≃ₗ[k]
      (Cohomology ((Scheme.Modules.pullback I.subschemeι).obj M) d ×
        (∀ i, Cohomology ((Scheme.Modules.pullback (J i).subschemeι).obj M) d)) :=
  nativeUnionActualComponentCohomologyProductEquiv k I J M d
end
end AuditBiranIINativeUnionActualComponentCohomologyProductLiteral
