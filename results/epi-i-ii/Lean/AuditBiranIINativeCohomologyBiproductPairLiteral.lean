import BiranIINativeCohomologyBiproductPair
namespace BiranII.NativeCohomologyBiproductPair.Literal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
variable (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
variable {ι : Type w} (F : ι → X.Modules) [HasBiproduct F] (d : ℕ)

theorem literal_native_cohomology_biproduct_projection (j : ι) :
    nativeCohomologyBiproductProjection k F d j =
      cohomologyMapBaseLinear k X (biproduct.π F j) d := rfl

theorem literal_native_cohomology_biproduct_injection (j : ι) :
    nativeCohomologyBiproductInjection k F d j =
      cohomologyMapBaseLinear k X (biproduct.ι F j) d := rfl

theorem literal_native_cohomology_biproduct_pair_same (j : ι) :
    (cohomologyMapBaseLinear k X (biproduct.π F j) d).comp
      (cohomologyMapBaseLinear k X (biproduct.ι F j) d) = LinearMap.id :=
  actual_native_cohomology_biproduct_pair_same k F d j

theorem literal_native_cohomology_biproduct_pair_other (j l : ι) (hlj : l ≠ j) :
    (cohomologyMapBaseLinear k X (biproduct.π F j) d).comp
      (cohomologyMapBaseLinear k X (biproduct.ι F l) d) = 0 :=
  actual_native_cohomology_biproduct_pair_other k F d j l hlj
end
end BiranII.NativeCohomologyBiproductPair.Literal
