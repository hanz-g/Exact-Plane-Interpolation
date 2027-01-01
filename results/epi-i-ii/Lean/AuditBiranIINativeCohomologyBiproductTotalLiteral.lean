import BiranIINativeCohomologyBiproductTotal
namespace BiranII.NativeCohomologyBiproductTotal.Literal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w
variable (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
variable {ι : Type w} [Fintype ι] (F : ι → X.Modules) [HasBiproduct F] (d : ℕ)

theorem literal_native_cohomology_biproduct_total :
    (∑ j, (cohomologyMapBaseLinear k X (biproduct.ι F j) d).comp
      (cohomologyMapBaseLinear k X (biproduct.π F j) d)) = LinearMap.id :=
  actual_native_cohomology_biproduct_total k F d
end
end BiranII.NativeCohomologyBiproductTotal.Literal
