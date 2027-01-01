import BiranIINativeFormalClosedFibreAffine
import Mathlib.AlgebraicGeometry.Properties

/-! Reducedness of an actual affine in a flat DVR family follows
from the same actual generic-open coefficient ring. Flat τ is a
nonzerodivisor, and the literal affine restriction is localization. -/
namespace BiranII.NativeDVRFlatAffineReduced
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace AlgebraicGeometry.Scheme.Modules
open BiranII.NativeFormalClosedFibreAffine
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "A" => (PowerSeries k)

theorem actual_native_DVR_flat_affine_reduced_of_generic
    {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of A))]
    [Flat (X ↘ Spec (CommRingCat.of A))]
    (hD : IsReduced (X.basicOpen (baseRingToGlobalSections A X (PowerSeries.X : A))).toScheme)
    (U : X.affineOpens) : _root_.IsReduced Γ(X,U.val) := by
  let τ := baseRingToGlobalSections A X (PowerSeries.X : A)
  let D := X.basicOpen τ
  let c : Γ(X,U.val) := X.presheaf.map U.val.leTop.op τ
  let E := X.basicOpen c
  have hE : E = U.val ⊓ D := X.basicOpen_res τ U.val.leTop.op
  let i : E ⟶ U.val := homOfLE (X.basicOpen_le c)
  let _ : Algebra Γ(X,U.val) Γ(X,E) := (X.presheaf.map i.op).hom.toAlgebra
  let _ : IsLocalization.Away c Γ(X,E) :=
    U.property.isLocalization_of_eq_basicOpen c i rfl
  have hc : c ∈ nonZeroDivisors Γ(X,U.val) :=
    mem_nonZeroDivisors_iff_left.mpr fun a ha =>
      (actual_native_DVR_flat_parameter_regular k U) (ha.trans (mul_zero c).symm)
  have hPow : Submonoid.powers c ≤ nonZeroDivisors Γ(X,U.val) := by
    rintro _ ⟨n,rfl⟩
    exact Submonoid.pow_mem _ hc n
  have hInj : Function.Injective (X.presheaf.map i.op).hom :=
    IsLocalization.injective Γ(X,E) hPow
  let _ : IsReduced D.toScheme := hD
  have hRange : E ≤ D.ι.opensRange :=
    (hE.le.trans inf_le_right).trans D.opensRange_ι.symm.le
  let _ : IsIso (D.ι.app E) := D.ι.isIso_app E hRange
  have hRed : _root_.IsReduced Γ(X,E) :=
    isReduced_of_injective (D.ι.app E).hom
      (ConcreteCategory.bijective_of_isIso (D.ι.app E)).1
  let _ : _root_.IsReduced Γ(X,E) := hRed
  exact isReduced_of_injective (X.presheaf.map i.op).hom hInj
end
end BiranII.NativeDVRFlatAffineReduced
