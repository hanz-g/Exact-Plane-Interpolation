import BiranIINativeCohomologyFiniteProduct
namespace AuditBiranIINativeCohomologyFiniteProductLiteral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeCohomologyFiniteProduct
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
def literal_nativeCohomologyFiniteProductLinearEquiv
    (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    {ι : Type w} [Finite ι] (F : ι → X.Modules) (d : ℕ) :
    Cohomology (∏ᶜ F) d ≃ₗ[k] ∀ j, Cohomology (F j) d :=
  nativeCohomologyFiniteProductLinearEquiv k F d
theorem literal_actual_native_cohomology_finite_product_projection
    (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    {ι : Type w} [Finite ι] (F : ι → X.Modules) (d : ℕ)
    (x : Cohomology (∏ᶜ F) d) (j : ι) :
    literal_nativeCohomologyFiniteProductLinearEquiv k F d x j =
      cohomologyMapBaseLinear k X (Pi.π F j) d x :=
  actual_native_cohomology_finite_product_projection k F d x j
end
end AuditBiranIINativeCohomologyFiniteProductLiteral
