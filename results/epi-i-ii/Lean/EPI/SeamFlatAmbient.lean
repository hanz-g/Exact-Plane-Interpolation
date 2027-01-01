import EPI.SeamFlatGcd

/-! The actual three-variable affine ring, its reduction modulo the original parameter, and coefficient lifts. -/
namespace EPI.Incidence.Coble.SeamFlat
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.Overlap EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.CenterMeet
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {j h a b d u v f g x : A} {σ : A →+* B}

open Polynomial
variable {P Q D : Polynomial A} {J : A}

variable {S : Expansion K m} {z : Fin 2 → K}

abbrev Ambient (K : Type*) [Field K] := Polynomial (Plane K)
abbrev residue (K : Type*) [Field K] : Ambient K →+* Polynomial (Bin K) :=
  Polynomial.mapRingHom (MvPolynomial.map PowerSeries.constantCoeff)

def vertical (K : Type*) [Field K] : Ambient K :=
  algebraMap (PowerSeries K) (Ambient K) PowerSeries.X

def liftPlane (p : Bin K) : Plane K := MvPolynomial.map PowerSeries.C p

theorem liftPlane_spec (p : Bin K) :
    MvPolynomial.map PowerSeries.constantCoeff (liftPlane p) = p := by
  rw [liftPlane,MvPolynomial.map_map,PowerSeries.constantCoeff_comp_C,MvPolynomial.map_id]

theorem residue_constant (p : Plane K) :
    residue K (C p) = C (MvPolynomial.map PowerSeries.constantCoeff p) := Polynomial.map_C _

theorem specializes (K : Type*) [Field K] : Specialization (residue K) (vertical K) := by
  have w : vertical K = C (MvPolynomial.C PowerSeries.X) := rfl
  refine ⟨?_,?_,?_⟩
  · intro y
    refine ⟨Polynomial.map (MvPolynomial.map PowerSeries.C) y,?_⟩
    have p : (MvPolynomial.map (σ:=Fin 2) (PowerSeries.constantCoeff (R:=K))).comp
        (MvPolynomial.map PowerSeries.C) = RingHom.id _ := RingHom.ext liftPlane_spec
    change Polynomial.map _ (Polynomial.map _ y) = y
    rw [Polynomial.map_map,p,Polynomial.map_id]
  · intro r
    rw [w,C_dvd_iff_dvd_coeff]
    constructor
    · intro u i
      apply (parameter_iff _).mpr
      rw [← Polynomial.coeff_map]
      change (residue K r).coeff i = 0
      rw [u,coeff_zero]
    intro y
    ext i : 2
    change (Polynomial.map (MvPolynomial.map PowerSeries.constantCoeff) r).coeff i = _
    rw [coeff_map,coeff_zero]
    exact (parameter_iff _).mp (y i)
  intro r k
  rw [w] at k
  exact (mul_eq_zero.mp k).resolve_left (C_ne_zero.mpr
    (MvPolynomial.C_ne_zero.mpr PowerSeries.X_ne_zero))
end
end EPI.Incidence.Coble.SeamFlat
