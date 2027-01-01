import EPI.SeamNodeLocalNatural
import Mathlib.RingTheory.PowerSeries.Trunc

/-! Nilpotent substitution in the original parameter ring by finite truncation. No topology or continuity assumption on a local map is needed. -/
namespace EPI.Incidence.Coble.NodeLocal
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.MarkedMeet
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge
open EPI.Incidence.Implicit
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ρ : A →+* K} {al : K →+* A}
variable {x y : Fin 2 → A} {z w : Fin 2 → K}
variable {F G : Bin A} {f g : Bin K} {a b c d : A} {I : Ideal A}

variable {n : ℕ} {σ ψ : PowerSeries K →+* A} {h : A}

theorem trunc_product (n : ℕ) (f g : PowerSeries K) :
    Polynomial.X ^ n ∣ PowerSeries.trunc n (f*g) -
      PowerSeries.trunc n f * PowerSeries.trunc n g := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro i k
  rw [Polynomial.coeff_sub,PowerSeries.coeff_trunc,ite_eq_left k,
      PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc f g k,
      ← Polynomial.coe_mul,Polynomial.coeff_coe,sub_self]

theorem parameter_eval (al : K →+* A) (h : A) :
    Polynomial.eval₂RingHom al h Polynomial.X = h :=
  Polynomial.eval₂_X ..

theorem nil_product (al : K →+* A) (t : h^n = 0) (f g : PowerSeries K) :
    Polynomial.eval₂RingHom al h (PowerSeries.trunc n (f*g)) =
      Polynomial.eval₂RingHom al h (PowerSeries.trunc n f) *
      Polynomial.eval₂RingHom al h (PowerSeries.trunc n g) := by
  rw [← map_mul,← sub_eq_zero,← map_sub]
  obtain ⟨r,e⟩ := trunc_product n f g
  rw [e,map_mul,map_pow,parameter_eval,t,zero_mul]

def substitute (al : K →+* A) (t : h^(n+2) = 0) : PowerSeries K →+* A where
  toFun f := Polynomial.eval₂RingHom al h (PowerSeries.trunc (n+2) f)
  map_zero' := by simp
  map_add' := by intros;simp
  map_one' := by rw [PowerSeries.trunc_one,map_one]
  map_mul' := nil_product al t

theorem substitute_spec (al : K →+* A) (t : h^(n+2) = 0) :
    (substitute al t).comp PowerSeries.C = al ∧ substitute al t PowerSeries.X = h := by
  constructor
  · ext x
    change Polynomial.eval₂RingHom al h (PowerSeries.trunc (n+2) (PowerSeries.C x)) = _
    rw [PowerSeries.trunc_C]
    exact Polynomial.eval₂_C ..
  · change Polynomial.eval₂RingHom al h (PowerSeries.trunc (n+2) PowerSeries.X) = _
    rw [PowerSeries.trunc_X,parameter_eval]

end
end EPI.Incidence.Coble.NodeLocal
