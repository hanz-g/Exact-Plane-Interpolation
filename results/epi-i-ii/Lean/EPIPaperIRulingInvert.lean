import EPIPaperIRulingMaps

/-! A reciprocal relation proved away from a Cartier divisor also holds on the whole chart overlap, including nilpotent points. -/
namespace EPI.Incidence.Coble.RulingPoint
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.SeamAffine
open EPI.Incidence.Coble.Reconstruct EPI.Incidence.Coble.Overlap
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.ModifiedChart
open EPI.Incidence.Coble.BridgeProduct
open EPI.Incidence.Coble.ProjectiveRows
open EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.LabelFrame
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees
open Polynomial
universe u
variable {K : Type u} [Field K] {m : ℕ} {S : Expansion K m} {i : Face}
variable {A B : Type u} [CommRing A] [CommRing B] {x y z : A}
variable {ρ : Plane K →+* A}

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec contract Rees)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open EPI.Incidence.Coble.PlaneBase (ofRing)

theorem regular_away {d : A} (h : IsLeftRegular d) (x : A) :
    IsLeftRegular (algebraMap A (Localization.Away x) d) := by
  have r : IsRegular d := ⟨h,fun a b w => h (by change d*a = d*b; rw [mul_comm d,mul_comm d];exact w)⟩
  exact (isRegular_iff_mem_nonZeroDivisors.mpr
    (IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers x) (Localization.Away x)
      (isRegular_iff_mem_nonZeroDivisors.mp r))).left

theorem extend_inverse {Y : Scheme.{u}} (f : SpecOf A ⟶ Y) (g : SpecOf B ⟶ Y)
    [IsOpenImmersion g] {x d : A} {y : B}
    (s : f ⁻¹ᵁ g.opensRange = (PrimeSpectrum.basicOpen x : (SpecOf A).Opens))
    (r : IsLeftRegular d)
    (test : ∀ {R : Type u} [CommRing R] (p : A →+* R) (q : B →+* R),
      ofRing p ≫ f = ofRing q ≫ g → IsLeftRegular (p d) → p x * q y = 1)
    {L : Type u} [CommRing L] (p : A →+* L) (q : B →+* L)
    (h : ofRing p ≫ f = ofRing q ≫ g) : p x * q y = 1 := by
  let i := algebraMap A (Localization.Away x)
  obtain ⟨k,w⟩ := (from_open f g s i).mpr (IsLocalization.Away.algebraMap_isUnit x)
  have a := test i k w (regular_away r x)
  have u := (from_open f g s p).mp ⟨q,h⟩
  let j : Localization.Away x →+* L := IsLocalization.Away.lift x u
  have l : j.comp i = p := RingHom.ext (fun _ => IsLocalization.Away.lift_eq x u _)
  have m : j.comp k = q := by
    apply faithful
    rw [← cancel_mono g,← compose,Category.assoc,← w,← Category.assoc,compose,l,h]
  rw [← l,← m,RingHom.comp_apply,RingHom.comp_apply,← map_mul,a,map_one]

end
end EPI.Incidence.Coble.RulingPoint
