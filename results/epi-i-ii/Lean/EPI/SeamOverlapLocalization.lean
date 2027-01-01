import EPI.SeamReesChangeResult

/-! A regular pair survives localization. The proof uses only clearing denominators and regularity in the original ring. -/
namespace EPI.Incidence.Coble.Overlap
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {P Q F G : Bin A} {j h a b d u v : A}
variable {σ : A →+* B} {τ : B →+* R} {x y : B}

variable {r : A} [Algebra A B] [IsLocalization.Away r B]

include r in
theorem away_parameter (l : ReesChange.Sequence j h)
    (e : algebraMap A B h * x = 0) : x = 0 := by
  let f := algebraMap A B
  have u : IsUnit (f r) := IsLocalization.Away.algebraMap_isUnit r
  obtain ⟨n,a,b⟩ := IsLocalization.Away.surj r x
  have t : f (h*a) = f 0 := by
    rw [map_mul,map_zero,← b,← mul_assoc,e,zero_mul]
  obtain ⟨m,d⟩ := IsLocalization.Away.exists_of_eq r t
  rw [mul_zero,mul_left_comm] at d
  have k := congrArg f (l.parameter _ d)
  rw [map_mul,map_pow,map_zero,← b] at k
  exact (u.pow n).mul_right_cancel (((u.pow m).mul_left_cancel
    (k.trans (mul_zero _).symm)).trans (zero_mul _).symm)

include r in
theorem away_residual (l : ReesChange.Sequence j h)
    (e : algebraMap A B h ∣ algebraMap A B j * x) : algebraMap A B h ∣ x := by
  let f := algebraMap A B
  have u : IsUnit (f r) := IsLocalization.Away.algebraMap_isUnit r
  obtain ⟨y,k⟩ := e
  obtain ⟨n,a,b⟩ := IsLocalization.Away.surj r x
  obtain ⟨m,c,d⟩ := IsLocalization.Away.surj r y
  have t : f (j * (a*r^m)) = f (h*(c*r^n)) := by
    simp only [map_mul,map_pow]
    rw [← b,← d,← mul_assoc,← mul_assoc,k]
    dsimp only [f]
    ring
  obtain ⟨w,p⟩ := IsLocalization.Away.exists_of_eq r t
  rw [mul_left_comm,mul_left_comm (r^w) h] at p
  have v := map_dvd f (l.residual _ ⟨_,p⟩)
  rw [map_mul,map_pow,map_mul,map_pow,← b,(u.pow w).dvd_mul_left,
    (u.pow m).dvd_mul_right,(u.pow n).dvd_mul_right] at v
  exact v

theorem away (l : ReesChange.Sequence j h) (r : A) (B : Type*) [CommRing B] [Algebra A B]
    [IsLocalization.Away r B] : ReesChange.Sequence (algebraMap A B j) (algebraMap A B h) :=
  ⟨fun _ => away_parameter (r:=r) l,fun _ => away_residual (r:=r) l⟩

end
end EPI.Incidence.Coble.Overlap
