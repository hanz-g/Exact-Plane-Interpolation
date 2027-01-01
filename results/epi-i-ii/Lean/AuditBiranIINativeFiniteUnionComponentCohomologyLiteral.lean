import BiranIINativeFiniteUnionComponentCohomology
namespace BiranII.NativeFiniteUnionComponentCohomology.Literal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeFiniteSchematicUnionLineRow BiranII.NativeFiniteUnionComponentCohomology
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
attribute [local instance] nativeClosedIdealActualGround

def literal_middle_actual_components (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] {ι : Type w} [Finite ι]
    (I : X.IdealSheafData) (J : ι → X.IdealSheafData) (M : X.Modules) (d : ℕ) :
    Cohomology (∏ᶜ nativeUnionComponent I J M) d ≃ₗ[k]
      (Cohomology ((Scheme.Modules.pullback I.subschemeι).obj M) d ×
        (∀ i, Cohomology ((Scheme.Modules.pullback (J i).subschemeι).obj M) d)) :=
  nativeUnionMiddleCohomologyActualEquiv k I J M d
end
end BiranII.NativeFiniteUnionComponentCohomology.Literal
