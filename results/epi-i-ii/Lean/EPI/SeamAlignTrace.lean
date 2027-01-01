import EPI.SeamAlign

/-! A single homogeneous calculation of the cancellation at both branches. In these coordinates the first-order displacement is minus the quotient frame. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image


open Bridge BiranII
variable {A : Type*} [CommRing A] {P : Bin A} {B C' : Bin (Bin K)}

variable {x : Point K} {p q : Bin K} {F : H 3 K}

open EPI.Leading

variable {a b : Rat K}

theorem endpoints_axis [Infinite K] (a : p.IsHomogeneous (n+1))
    (l : eval ![0,1] p = 0) (h : eval ![1,0] p = 0) : axis K ∣ p := by
  obtain ⟨r,t,rfl⟩ := binary_div a h
  have q : Bridge.atPair 0 1 r = 0 := by
    rw [map_mul,eval_X] at l
    exact (one_mul _).symm.trans l
  rw [axis,mul_comm (X _ : Bin K)]
  exact mul_dvd_mul_left _ (x_dvd t q)

def discrepancy (x : Point K) (f : R K) : Bin K :=
  conic K * jetTrace x 6 1 f + finite x ^ 2

theorem Aligned.divisible [CharZero K] (t : Aligned x f) :
    axis K ∣ discrepancy x f := by
  obtain ⟨F,l,rfl⟩ := lift_form t.degree
  have b := pull_hom x l
  rw [Cusp.trace_formula l t.order x,pow_one] at b
  have r := homogeneous_quotient (n:=34) (axis_form K) (axis_nonzero K) b
  apply endpoints_axis (n:=35) (((conic_form K).mul r).add ((finite_hom x).pow 2))
  · rw [map_add,map_mul,trace_start _ t.order,map_pow,(endpoints_finite x).1,
      show eval ![(0:K),1] (conic K) = 2 by
        change Bridge.atPair 0 1 (conic K) = _
        rw [conic_value];ring,← mul_assoc,t.start,neg_add_cancel]
  rw [map_add,map_mul,trace_end _ t.order,map_pow,(endpoints_finite x).2,t.finish,
    show eval ![(1:K),0] (conic K) = 1 by
      change Bridge.atPair 1 0 (conic K) = _
      rw [conic_value];ring]
  ring

end
end EPI.Incidence.Coble.Seam
