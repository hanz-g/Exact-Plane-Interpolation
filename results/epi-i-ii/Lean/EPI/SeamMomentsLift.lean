import EPI.SeamMomentsResidue

/-! Transfer the two unit tests through the actual Hensel solution and its characteristic-zero coordinate field. -/
namespace EPI.Incidence.Coble.Moments
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastSmooth EPI.Incidence.Coble.FastContacts
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} [Fintype ι] {f g : ι → A} {a b : A} {x : Point K}
variable {e : FieldOfDefinition →+* K} {n : ℕ}

theorem lift_moment (e : FieldOfDefinition →+* K)
    (h : IsUnit (moment (paired start) n)) : moment (parameters (point e)) n ≠ 0 := by
  have k : IsUnit (moment (paired solution) n) := by
    apply unit_of_red
    rw [moment_map,paired_map,Marked.residue]
    exact h
  rw [parameters_eq (point_solves e) (opens e),point,← paired_map,← moment_map]
  apply (map_ne_zero_iff e e.injective).mpr
  apply (map_ne_zero_iff loc loc.injective).mp
  rw [moment_map,paired_map,loc_model,localPoint,← paired_map,← moment_map]
  exact (k.map realize).ne_zero

theorem marked_two (e : FieldOfDefinition →+* K) :
    moment (parameters (point e)) 2 ≠ 0 := by
  apply lift_moment
  rw [moment_two]
  exact isUnit_iff_exists.mpr ⟨entry 9 0,rfl,rfl⟩

theorem marked_three (e : FieldOfDefinition →+* K) :
    moment (parameters (point e)) 3 ≠ 0 := by
  apply lift_moment
  rw [moment_three]
  exact isUnit_iff_exists.mpr ⟨entry 3 0,rfl,rfl⟩
end
end EPI.Incidence.Coble.Moments
