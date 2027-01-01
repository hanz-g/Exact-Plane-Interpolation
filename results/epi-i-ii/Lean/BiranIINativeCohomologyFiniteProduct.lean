import BiranIINativeCohomologyBiproductWarm

/-! Finite products of the ACTUAL native module sheaves. The finite biproduct calculation is
factored from the pinned TauCeti AlgebraicGeometry/Cohomology/Biproduct.lean (Apache-2.0) into
the exact linear matrix and actual cohomology biproduct proof modules. The public equivalence
uses the actual product projections, over the same ground ring, in every degree and for an
arbitrary finite label universe. -/
namespace BiranII.NativeCohomologyFiniteProduct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeCohomologyBiproductWarm
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

def nativeCohomologyFiniteProductLinearEquiv
    (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    {ι : Type w} [Finite ι] (F : ι → X.Modules) (d : ℕ) :
    Cohomology (∏ᶜ F) d ≃ₗ[k] ∀ j, Cohomology (F j) d :=
  LinearEquiv.ofBijective
    (LinearMap.pi fun j ↦ cohomologyMapBaseLinear k X (Pi.π F j) d) (by
      classical
      let _ : Fintype ι := Fintype.ofFinite ι
      let _ : HasBiproduct F := HasBiproduct.of_hasProduct F
      let E := (cohomologyBaseLinearEquivOfIso k (biproduct.isoProduct F).symm d).trans
        (nativeCohomologyBiproductWarmEquiv k F d)
      have hval (x : Cohomology (∏ᶜ F) d) (j : ι) :
          E x j = cohomologyMapBaseLinear k X (Pi.π F j) d x := by
        calc
          E x j = cohomologyMapBaseLinear k X (biproduct.π F j) d
              (cohomologyBaseLinearEquivOfIso k (biproduct.isoProduct F).symm d x) :=
            actual_native_cohomology_biproduct_projection k F d
              (cohomologyBaseLinearEquivOfIso k (biproduct.isoProduct F).symm d x) j
          _ = cohomologyMapBaseLinear k X (Pi.π F j) d x := by
            rw [cohomologyBaseLinearEquivOfIso_apply,← LinearMap.comp_apply,
              ← cohomologyMapBaseLinear_comp]
            have hπ : (biproduct.isoProduct F).inv ≫ biproduct.π F j = Pi.π F j := by
              rw [biproduct.isoProduct_inv,biproduct.lift_π]
            exact congrArg (fun g : (∏ᶜ F) ⟶ F j => cohomologyMapBaseLinear k X g d x) hπ
      have hEq : (⇑(LinearMap.pi fun j ↦ cohomologyMapBaseLinear k X (Pi.π F j) d) :
          Cohomology (∏ᶜ F) d → (∀ j, Cohomology (F j) d)) = ⇑E := by
        funext x j
        exact (hval x j).symm
      rw [hEq]
      exact E.bijective)

theorem actual_native_cohomology_finite_product_projection
    (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    {ι : Type w} [Finite ι] (F : ι → X.Modules) (d : ℕ)
    (x : Cohomology (∏ᶜ F) d) (j : ι) :
    nativeCohomologyFiniteProductLinearEquiv k F d x j =
      cohomologyMapBaseLinear k X (Pi.π F j) d x := rfl
end
end BiranII.NativeCohomologyFiniteProduct
