import EPI.SeamNewtonChart

/-! Two polynomial determinant opens cover the actual center at every located point. -/
namespace EPI.Incidence.Coble.NewtonFrame
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame
open EPIOneMarkedRees EPI.PolynomialJet Bridge
open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastSmooth
variable {K A : Type*} [Field K] [CommRing A]
variable {e : FieldOfDefinition →+* K} {D : Expansion K 11} {E : Expansion K 1}
variable {M : Frame K} {z ν : Fin 2 → K} {x y : K}

def Good (e : FieldOfDefinition →+* K) (D : Expansion K 11) (E : Expansion K 1)
    (x y : K) (z : Fin 2 → K) := MvPolynomial.eval z (chart e D E x y).det ≠ 0

def output (h : Good e D E x y z) : Frame K :=
  ((chart e D E x y).map (MvPolynomial.eval z)).frame
    (by rw [Matrix2.map_det];exact h)

variable [CharZero K]

theorem good_iff (t : Framed e D E z ν M) :
    Good e D E x y z ↔
      MvPolynomial.eval z (residualRows E 0)*x + MvPolynomial.eval z (residualRows E 1)*y ≠ 0 := by
  rw [Good,← Matrix2.map_det,chart_eval]
  exact nonsingular (fast t) (slow t)

theorem cover (t : Located e D E z ν) :
    Good e D E 1 0 z ∨ Good e D E 0 1 z := by
  obtain ⟨M,k⟩ := t.frame
  rw [good_iff k,good_iff k]
  simpa only [mul_one,mul_zero,zero_add,add_zero] using slow_nonzero (slow k)

theorem multiple (t : Framed e D E z ν M) (h : Good e D E x y z) :
    Multiple ((chart e D E x y).map (MvPolynomial.eval z)) M := by
  rw [chart_eval]
  exact formula_multiple (fast t) (slow t) ((good_iff t).mp h)
end
end EPI.Incidence.Coble.NewtonFrame
