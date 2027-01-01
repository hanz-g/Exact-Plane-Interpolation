import BiranIINativeDVRFlatAffineReduced
import BiranIINativeDVRFlatGenericDense

/-! Actual integral generic fibre plus flatness over the DVR implies
the actual total family is integral. Density is going-down; reducedness
is checked on literal affine localizations and sheaf section equality. -/
namespace BiranII.NativeDVRFlatTotalIntegral
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace AlgebraicGeometry.Scheme.Modules
open BiranII.NativeDVRFlatAffineReduced BiranII.NativeDVRFlatGenericDense
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "A" => (PowerSeries k)

theorem actual_native_DVR_flat_total_integral_of_generic
    {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of A))]
    [Flat (X ↘ Spec (CommRingCat.of A))]
    (hD : IsIntegral (X.basicOpen (baseRingToGlobalSections A X (PowerSeries.X : A))).toScheme) :
    IsIntegral X := by
  let D := X.basicOpen (baseRingToGlobalSections A X (PowerSeries.X : A))
  let _ : IsIntegral D.toScheme := hD
  have hDense : Dense (D : Set X) := actual_native_DVR_flat_generic_open_dense k
  let _ : IrreducibleSpace ↥D := inferInstanceAs (IrreducibleSpace D.toScheme)
  have hI : IsIrreducible (D : Set X) := IsIrreducible.of_subtype
  have hX : IsIrreducible (Set.univ : Set X) := hDense.closure_eq ▸ hI.closure
  let _ : IrreducibleSpace X := (irreducibleSpace_def X).mpr hX
  have hR : IsReduced X := by
    constructor
    intro U
    constructor
    intro a ha
    apply X.IsSheaf.section_ext
    intro x hx
    obtain ⟨V,hVa,hxV,hVU⟩ := exists_isAffineOpen_mem_and_subset hx
    let _ : _root_.IsReduced Γ(X,V) :=
      actual_native_DVR_flat_affine_reduced_of_generic k (inferInstanceAs (IsReduced D.toScheme)) ⟨V,hVa⟩
    let r := X.presheaf.map (homOfLE hVU).op
    exact ⟨V,hVU,hxV,(ha.map r.hom).eq_zero.trans (map_zero r.hom).symm⟩
  let _ : IsReduced X := hR
  exact isIntegral_of_irreducibleSpace_of_isReduced X
end
end BiranII.NativeDVRFlatTotalIntegral
