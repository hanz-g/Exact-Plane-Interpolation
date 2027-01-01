import BiranIINativeFiniteLinearProjection
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! Actual native cohomology maps of the projections/injections of the SAME
biproduct, and their diagonal/off-diagonal composition. The finite total
identity is deliberately a separate leaf to avoid elaborating the full
derived-cohomology finite-sum instances together. -/
namespace BiranII.NativeCohomologyBiproductPair
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
variable (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
variable {ι : Type w} (F : ι → X.Modules) [HasBiproduct F] (d : ℕ)

def nativeCohomologyBiproductProjection (j : ι) :
    Cohomology (⨁ F) d →ₗ[k] Cohomology (F j) d :=
  cohomologyMapBaseLinear k X (biproduct.π F j) d

def nativeCohomologyBiproductInjection (j : ι) :
    Cohomology (F j) d →ₗ[k] Cohomology (⨁ F) d :=
  cohomologyMapBaseLinear k X (biproduct.ι F j) d

theorem actual_native_cohomology_biproduct_pair_same (j : ι) :
    (nativeCohomologyBiproductProjection k F d j).comp
      (nativeCohomologyBiproductInjection k F d j) = LinearMap.id :=
  (cohomologyMapBaseLinear_comp k X (biproduct.ι F j) (biproduct.π F j) d).symm.trans
    ((congrArg (fun f : F j ⟶ F j => cohomologyMapBaseLinear k X f d)
      (biproduct.ι_π_self F j)).trans (cohomologyMapBaseLinear_id k X (F j) d))

theorem actual_native_cohomology_biproduct_pair_other (j l : ι) (hlj : l ≠ j) :
    (nativeCohomologyBiproductProjection k F d j).comp
      (nativeCohomologyBiproductInjection k F d l) = 0 :=
  (cohomologyMapBaseLinear_comp k X (biproduct.ι F l) (biproduct.π F j) d).symm.trans
    ((congrArg (fun f : F l ⟶ F j => cohomologyMapBaseLinear k X f d)
      (biproduct.ι_π_ne F hlj)).trans (cohomologyMapBaseLinear_zero k X (F l) (F j) d))
end
end BiranII.NativeCohomologyBiproductPair
