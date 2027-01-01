import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! The true closed fibre of any flat formal family is the actual
principal parameter ideal, with the real affine parameter
coefficient regular. No alternative divisor or family is introduced. -/
namespace BiranII.NativeFormalClosedFibreAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry.Scheme.Modules
open Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "A" => (PowerSeries k)

theorem actual_native_DVR_closed_fibre_ideal
    {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of A))] (U : X.affineOpens) :
    ((pullback.fst (X ↘ Spec (CommRingCat.of A))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : A →+* k)))).ker).ideal U =
      Ideal.span {X.presheaf.map U.val.leTop.op (baseRingToGlobalSections A X (PowerSeries.X : A))} := by
  let p := (X ↘ Spec (CommRingCat.of A))
  let c := CommRingCat.ofHom (PowerSeries.constantCoeff : A →+* k)
  have hSurj : Function.Surjective c := fun a => ⟨PowerSeries.C a, PowerSeries.constantCoeff_C a⟩
  let _ : IsClosedImmersion (Spec.map c) := IsClosedImmersion.spec_of_surjective c hSurj
  have hk : RingHom.ker (PowerSeries.constantCoeff : A →+* k) =
      Ideal.span ({PowerSeries.X} : Set A) := by
    apply Ideal.ext
    intro a
    rw [RingHom.mem_ker,Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]
  change (pullback.fst p (Spec.map c)).ker.ideal U = _
  rw [Scheme.Hom.ker_pullback_fst_Spec_map c p]
  change (ofIdealTop ((RingHom.ker (PowerSeries.constantCoeff : A →+* k)).map
    (baseRingToGlobalSections A X))).ideal U = _
  rw [hk,Ideal.map_span,Set.image_singleton,ofIdealTop_ideal,Ideal.map_span,Set.image_singleton]
  rfl

theorem actual_native_DVR_flat_parameter_regular
    {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of A))]
    [Flat (X ↘ Spec (CommRingCat.of A))] (U : X.affineOpens) :
    Function.Injective (fun r : Γ(X,U.val) =>
      X.presheaf.map U.val.leTop.op (baseRingToGlobalSections A X (PowerSeries.X : A)) * r) := by
  let p := (X ↘ Spec (CommRingCat.of A))
  let ρ : A →+* Γ(X,U.val) := ((X.baseRingToStructurePresheaf A).app (op U.val)).hom
  have hp : (p.appLE ⊤ U.val le_top).hom.Flat :=
    p.flat_appLE (isAffineOpen_top _) U.property le_top
  have hIso : (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom.Flat :=
    RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).inv)
  have hρ : ρ.Flat := by
    change ((X.baseRingToStructurePresheaf A).app (op U.val)).hom.Flat
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]
    exact hIso.comp hp
  let _ : Algebra A Γ(X,U.val) := ρ.toAlgebra
  let _ : Module.Flat A Γ(X,U.val) := hρ
  have hX : (PowerSeries.X : A) ∈ nonZeroDivisors A :=
    mem_nonZeroDivisors_iff_ne_zero.mpr PowerSeries.X_ne_zero
  have hR : IsSMulRegular Γ(X,U.val) (PowerSeries.X : A) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors hX
  change Function.Injective (fun r : Γ(X,U.val) => ρ PowerSeries.X * r)
  intro a b hab
  apply hR
  change ρ PowerSeries.X * a = ρ PowerSeries.X * b
  exact hab
end
end BiranII.NativeFormalClosedFibreAffine
