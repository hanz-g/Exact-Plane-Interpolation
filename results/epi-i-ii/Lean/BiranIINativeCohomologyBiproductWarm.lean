import BiranIINativeCohomologyBiproductPair
import BiranIINativeCohomologyBiproductTotal
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! The three actual native cohomology biproduct identities, without
repeating the large generic linear sum proof on scheme module carriers.
These are the actual ground-linear cohomology maps of the category
arrows of this same family, in every degree. -/
namespace BiranII.NativeCohomologyBiproductWarm
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeFiniteLinearProjection
open BiranII.NativeCohomologyBiproductPair BiranII.NativeCohomologyBiproductTotal
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w
variable (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
variable {ι : Type w} [Fintype ι] (F : ι → X.Modules) [HasBiproduct F] (d : ℕ)

def nativeCohomologyBiproductWarmEquiv :
    Cohomology (⨁ F) d ≃ₗ[k] ∀ j, Cohomology (F j) d :=
  finiteLinearProjectionEquiv k (Cohomology (⨁ F) d)
    (fun j => Cohomology (F j) d)
    (nativeCohomologyBiproductProjection k F d)
    (nativeCohomologyBiproductInjection k F d)
    (actual_native_cohomology_biproduct_pair_same k F d)
    (actual_native_cohomology_biproduct_pair_other k F d)
    (actual_native_cohomology_biproduct_total k F d)

theorem actual_native_cohomology_biproduct_projection
    (x : Cohomology (⨁ F) d) (j : ι) :
    nativeCohomologyBiproductWarmEquiv k F d x j =
      cohomologyMapBaseLinear k X (biproduct.π F j) d x :=
  finite_linear_projection_equiv_value k (Cohomology (⨁ F) d)
    (fun l => Cohomology (F l) d)
    (nativeCohomologyBiproductProjection k F d)
    (nativeCohomologyBiproductInjection k F d)
    (actual_native_cohomology_biproduct_pair_same k F d)
    (actual_native_cohomology_biproduct_pair_other k F d)
    (actual_native_cohomology_biproduct_total k F d) x j
end
end BiranII.NativeCohomologyBiproductWarm
