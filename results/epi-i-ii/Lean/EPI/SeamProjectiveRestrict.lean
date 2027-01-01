import EPI.SeamProjectiveChange

/-! Descending an overlap through the closed fiber whenever it kills the base parameter. -/
namespace EPI.Incidence.Coble.ProjectiveRows
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.SplitSections
open EPIOneMarkedRees EPI.PolynomialJet Bridge
open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastSmooth
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {D : Expansion K 11} {E : Expansion K 1}
variable {M : Frame K} {z ν : Fin 2 → K} {x y : K}

open MvPolynomial

variable {D' : Expansion K 11} {E' : Expansion K 1} {m n : ℕ} {H : Expansion K m}
variable {ρ ξ : Bin K →+* A} {x' y' : K} {α β u t a b k : A}

def restrictBase (φ : Plane K →+* A) : Bin K →+* A :=
  φ.comp (MvPolynomial.map PowerSeries.C)

theorem reduce_lift (F : Bin K) :
    MvPolynomial.map PowerSeries.constantCoeff (MvPolynomial.map PowerSeries.C F) = F := by
  have y : (PowerSeries.constantCoeff (R:=K)).comp PowerSeries.C = RingHom.id K := by
    ext; simp
  rw [MvPolynomial.map_map,y,MvPolynomial.map_id]

theorem restrict_closed (ρ : Bin K →+* A) : restrictBase (closed ρ) = ρ := by
  apply RingHom.ext
  intro F
  rw [restrictBase,RingHom.comp_apply,closed,RingHom.comp_apply,reduce_lift]

theorem kill_tail {φ : Plane K →+* A} (p : φ (C PowerSeries.X) = 0)
    (f : PowerSeries K) : φ (C (PowerSeries.C (PowerSeries.constantCoeff f))) = φ (C f) := by
  have h : PowerSeries.X ∣ PowerSeries.C (PowerSeries.constantCoeff f) - f := by
    rw [PowerSeries.X_dvd_iff,map_sub,PowerSeries.constantCoeff_C,sub_self]
  obtain ⟨u,d⟩ := h
  rw [← sub_eq_zero,← map_sub,← map_sub,d,map_mul,map_mul,p,zero_mul]

theorem closed_restrict {φ : Plane K →+* A} (p : φ (C PowerSeries.X) = 0) :
    closed (restrictBase φ) = φ := by
  ext i
  · simp only [RingHom.comp_apply,closed_C,restrictBase,map_C]
    exact kill_tail p i
  rw [closed_X,restrictBase,RingHom.comp_apply,map_X]

end
end EPI.Incidence.Coble.ProjectiveRows
