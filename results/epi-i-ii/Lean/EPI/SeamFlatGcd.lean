import EPI.SeamFlatPower

/-! One common divisor of J and a chosen coefficient clears all syzygies. The old chart also has a factor X in its reduction. -/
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

theorem test_gcd [IsDomain A] [GCDMonoid A] [GCDMonoid (Polynomial A)]
    (k : J ≠ 0) (P : Polynomial A) (i : ℕ) :
    DivisorTest (C J) P (C (gcd J (P.coeff i))) := by
  intro q t
  have y : gcd (C J) P ∣ C J := gcd_dvd_left _ _
  have z : gcd (C J) P ∣ P := gcd_dvd_right _ _
  let a := (gcd (C J) P).coeff 0
  have h : gcd (C J) P = C a := by
    apply eq_C_of_natDegree_le_zero
    exact (natDegree_le_of_dvd y (C_ne_zero.mpr k)).trans (le_of_eq (natDegree_C J))
  rw [h] at y z
  have e := (C_dvd_iff_dvd_coeff _ _).mp y 0
  rw [coeff_C_zero] at e
  have l := dvd_gcd e ((C_dvd_iff_dvd_coeff _ _).mp z i)
  apply (dvd_gcd_mul_of_dvd_mul t).trans
  rw [h]
  exact mul_dvd_mul_right (map_dvd C l) _

theorem test_times_X [IsDomain A] (k : P.coeff 0 ≠ 0)
    (t : DivisorTest (C J) P D) : DivisorTest (C J*X) P D := by
  intro q l
  have y : X ∣ P*q := (dvd_mul_left X (C J)).trans l
  rw [X_dvd_iff] at y
  change Polynomial.constantCoeff (P*q) = 0 at y
  rw [map_mul] at y
  obtain ⟨r,rfl⟩ := X_dvd_iff.mpr ((mul_eq_zero.mp y).resolve_left k)
  rw [mul_left_comm P] at l
  rw [mul_comm (C J)] at l
  rw [mul_left_comm D,mul_comm (C J)]
  exact mul_dvd_mul_left X (t r ((mul_dvd_mul_iff_left X_ne_zero).mp l))

theorem test_negative (t : DivisorTest f g d) : DivisorTest (-f) g d := by
  simpa only [DivisorTest,neg_dvd] using t
end
end EPI.Incidence.Coble.SeamFlat
