import BiranIINativeFiniteLinearProjection
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! The actual linear total identity on the native biproduct cohomology.
Use the categorical sum of the actual projection/injection arrows first,
then the pinned derived cohomology map-sum theorem. No broad simp over the
full derived cohomology scalar structures. -/
namespace BiranII.NativeCohomologyBiproductTotal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w
variable (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
variable {ι : Type w} [Fintype ι] (F : ι → X.Modules) [HasBiproduct F] (d : ℕ)

theorem actual_native_cohomology_biproduct_total :
    (∑ j, (cohomologyMapBaseLinear k X (biproduct.ι F j) d).comp
      (cohomologyMapBaseLinear k X (biproduct.π F j) d)) = LinearMap.id := by
  let P : X.Modules := ⨁ F
  let H : (P ⟶ P) → (Cohomology P d →ₗ[k] Cohomology P d) :=
    fun f => cohomologyMapBaseLinear k X f d
  let a (j : ι) : P ⟶ P := biproduct.π F j ≫ biproduct.ι F j
  calc
    _ = ∑ j, H (a j) := Finset.sum_congr rfl (fun j _ =>
      (cohomologyMapBaseLinear_comp k X (biproduct.π F j) (biproduct.ι F j) d).symm)
    _ = H (∑ j, a j) :=
      (cohomologyMapBaseLinear_sum k X Finset.univ a d).symm
    _ = H (𝟙 P) := congrArg H (biproduct.total (f := F))
    _ = LinearMap.id := cohomologyMapBaseLinear_id k X P d

end
end BiranII.NativeCohomologyBiproductTotal
