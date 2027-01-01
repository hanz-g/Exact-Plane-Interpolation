import EPI.SeamProjectiveActive

/-! The actual closed Rees overlap determines a unique transition unit over arbitrary commutative test rings. -/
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

def Change (e : FieldOfDefinition →+* K) (D : Expansion K 11) (E : Expansion K 1)
    (x y : K) (ρ : Bin K →+* A) (D' : Expansion K 11) (E' : Expansion K 1)
    (x' y' : K) (ξ : Bin K →+* A) (a b : A) :=
  ∃! k, RelatedRows (matrix e D E x y ρ) (matrix e D' E' x' y' ξ) a b k

theorem change [CharZero K] (p : Active e D E x y ρ) (q : Active e D' E' x' y' ξ)
    (c : ∀ d, closed ξ (C d) = closed ρ (C d)) (a : IsUnit α)
    (g : ∀ u v,
      (ModelPoint D' (closed ξ) (α*u+β*v) v ↔ ModelPoint D (closed ρ) u v) ∧
      (ModelPoint E' (closed ξ) (α*u+β*v) v ↔ ModelPoint E (closed ρ) u v)) :
    Change e D E x y ρ D' E' x' y' ξ α β := by
  have t : ξ.comp C = ρ.comp C := by
    apply RingHom.ext
    intro x
    have h := c (PowerSeries.C x)
    rw [closed_C,closed_C,PowerSeries.constantCoeff_C] at h
    exact h
  have l := q.tests
  rw [t] at l
  obtain ⟨k,f⟩ := unit_change e (ρ.comp C) p.tests l a (β:=β)
    (fun u v w => (q.fast _ _).mp ((g u v).1.mpr ((p.fast _ _).mpr w)))
    (fun u v w => (q.slow _ _).mp ((g u v).2.mpr ((p.slow _ _).mpr w)))
  exact ⟨k,f,fun _ s => (s.unique f).2.2⟩
end
end EPI.Incidence.Coble.ProjectiveRows
