import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! Density of the genuine generic open of a flat formal family.
Use going-down through the original flat morphism, not a choice
of an alternate dense subscheme. -/
namespace BiranII.NativeDVRFlatGenericDense
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "A" => (PowerSeries k)

theorem actual_native_DVR_flat_generic_open_dense
    {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of A))]
    [Flat (X ↘ Spec (CommRingCat.of A))] :
    Dense ((X.basicOpen (baseRingToGlobalSections A X (PowerSeries.X : A)) : X.Opens) : Set X) := by
  let p := (X ↘ Spec (CommRingCat.of A))
  let c := (Scheme.ΓSpecIso (CommRingCat.of A)).inv (PowerSeries.X : A)
  let b : (Spec (CommRingCat.of A)).Opens := (Spec (CommRingCat.of A)).basicOpen c
  let D := X.basicOpen (baseRingToGlobalSections A X (PowerSeries.X : A))
  have hD : p ⁻¹ᵁ b = D := Scheme.preimage_basicOpen_top p c
  let o : Spec (CommRingCat.of A) := (⊥ : PrimeSpectrum A)
  have ho : o ∈ b := by
    change o ∈ (Spec (CommRingCat.of A)).basicOpen c
    rw [show c = (Scheme.ΓSpecIso (CommRingCat.of A)).inv (PowerSeries.X : A) from rfl,
      basicOpen_eq_of_affine]
    change (PowerSeries.X : A) ∉ (⊥ : Ideal A)
    exact fun h => PowerSeries.X_ne_zero (Ideal.mem_bot.mp h)
  apply dense_iff_inter_open.mpr
  intro V hV hVn
  obtain ⟨x,hx⟩ := hVn
  have hs : o ⤳ p x :=
    (PrimeSpectrum.le_iff_specializes o (p x)).mp bot_le
  obtain ⟨y,hy,hpy⟩ := Flat.generalizingMap p hs
  have hyD : y ∈ D := hD ▸ (Scheme.Hom.mem_preimage p).mpr (hpy.symm ▸ ho)
  exact ⟨y,hy.mem_open hV hx,hyD⟩
end
end BiranII.NativeDVRFlatGenericDense
