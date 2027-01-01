import BiranIINativeCohomologyFiniteProduct
import BiranIINativeFiniteSchematicUnionLineRow

/-! The exact finite product comparison on the original Option-indexed native component family, before changing any closed-component ground. -/
namespace BiranII.NativeFiniteUnionComponentCohomology
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeFiniteSchematicUnionLineRow BiranII.NativeCohomologyFiniteProduct
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
variable {ι : Type w} [Finite ι] (I : X.IdealSheafData) (J : ι → X.IdealSheafData) (M : X.Modules)

def nativeUnionMiddleToOptionCohomologyEquiv (d : ℕ) :
    Cohomology (∏ᶜ nativeUnionComponent I J M) d ≃ₗ[k]
      (∀ o : Option ι, Cohomology (nativeUnionComponent I J M o) d) :=
  nativeCohomologyFiniteProductLinearEquiv k (nativeUnionComponent I J M) d
end
end BiranII.NativeFiniteUnionComponentCohomology
