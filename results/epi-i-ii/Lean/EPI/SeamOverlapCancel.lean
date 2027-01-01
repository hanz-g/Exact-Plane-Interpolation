import EPI.SeamOverlapLocalization

/-! Remove the common radius before passing to the exceptional divisor. Only the angular coordinate is inverted. -/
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

variable {t k u₀ v₀ z a' b' : A}

theorem base_quotient (l : ReesChange.Sequence u h) (e : t*k = 1)
    (p : u^2 * j + a*h = (u*t)^2 * v + b*h) :
    ∃! c, v = k^2 * j + c*h := by
  have q : h ∣ (v - k^2 * j)*u^2 := by
    refine ⟨k^2*(a-b),?_⟩
    linear_combination -k^2 * p - (u^2*v*(t*k+1)) * e
  obtain ⟨c,d⟩ := l.many _ q
  rw [mul_comm h c] at d
  have z : v = k^2 * j + c*h := by rw [← d,add_comm,sub_add_cancel]
  refine ⟨c,z,fun y w => ?_⟩
  have n := add_left_cancel (w.symm.trans z)
  apply sub_eq_zero.mp
  apply l.parameter
  rw [mul_sub,mul_comm h,mul_comm h,n,sub_self]

theorem curve_quotient (l : ∀ z : A, u*z = 0 → z = 0) (e : t*k = 1)
    (p : u^n * j = (u*t)^n * v) : v = k^n * j := by
  have q (m : ℕ) (x : A) (h : u^m*x = 0) : x = 0 := by
    induction m with
    | zero => simpa using h
    | succ m ih =>
      rw [pow_succ',mul_assoc] at h
      exact ih (l _ h)
  apply sub_eq_zero.mp
  apply q n
  rw [mul_sub,mul_left_comm (u^n),p,mul_pow,← mul_assoc,← mul_assoc,
    mul_comm (k^n) (u^n),mul_assoc (u^n),← mul_pow,mul_comm k,e,one_pow,mul_one,sub_self]

end
end EPI.Incidence.Coble.Overlap
