import BiranIINativeCohomologyBiproductWarm
namespace BiranII.NativeCohomologyBiproductWarm.Literal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeFiniteLinearProjection
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w
variable (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
variable {ι : Type w} [Fintype ι] (F : ι → X.Modules) [HasBiproduct F] (d : ℕ)

theorem literal_native_cohomology_biproduct_projection :
    ∃ e : Cohomology (⨁ F) d ≃ₗ[k] (∀ j, Cohomology (F j) d),
      ∀ x j, e x j = cohomologyMapBaseLinear k X (biproduct.π F j) d x :=
  ⟨BiranII.NativeCohomologyBiproductWarm.nativeCohomologyBiproductWarmEquiv k F d,
    BiranII.NativeCohomologyBiproductWarm.actual_native_cohomology_biproduct_projection k F d⟩
end
end BiranII.NativeCohomologyBiproductWarm.Literal
