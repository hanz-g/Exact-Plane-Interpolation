import EPI.MiddleRadius

/-! Simultaneous nonintegral pole realization for the two short lifts and any common sufficiently small positive displacement of both slopes. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Moment

namespace One

variable {r : Row} {ε : ℝ} {i : ℕ}

theorem lift_range (m : ℕ) : liftAt m = 0 ∨ liftAt m = 1 := by
  unfold liftAt
  split <;> simp

theorem long_strict (u : Ready r) (p : 0 < ε) (q : ε ≤ radius r) (w : i < r.a) (d : ℤ) :
    Strict ((d:ℝ)/(4*r.den)+(r.slope+ε)*r.j i/2) (long r i d) := by
  have := u.pos
  have h := perturb (show 0 < 4*r.den by have := u.den; omega)
    (show 0 < 2*(r.den:ℝ)*ε by positivity) (u.small_step p q w)
      (Row.odd u.even i w).1 (r.lam*r.j i+d)
  push_cast at h
  unfold Row.slope long sign
  convert h using 1
  field_simp
  ring

theorem last_strict (u : Ready r) (p : 0 < ε) (q : ε ≤ radius r) (w : i < r.a) :
    Strict ((liftAt r.m:ℝ)*r.n/2-(r.shortSlope+ε)*r.j i/2) (right r i) := by
  have := u.pos
  have t : |(r.den:ℝ)*ε*(-r.j i:ℤ)| < 1 := by
    push_cast
    rw [abs_lt]
    have k := abs_lt.mp (u.small_step p q w)
    constructor <;> linarith only [k]
  have h := perturb (show 0 < 2*r.den by have := u.den; omega)
    (show 0 < (r.den:ℝ)*ε by positivity) t
      (neg_ne_zero.mpr (Row.odd u.even i w).1)
      (liftAt r.m*(r.n:ℤ)*r.den-r.sig*r.j i)
  simp only [neg_lt_zero] at h
  push_cast at h
  unfold Row.shortSlope right
  convert h using 1
  field_simp
  ring

theorem short_strict (u : Ready r) (p : 0 < ε) (q : ε ≤ radius r) (w : i < r.a) :
    Strict ((9-(liftAt r.m:ℝ))*r.n/2+(1-(r.shortSlope+ε))*r.j i/2) (short r i) := by
  have t : r.n-i < r.a := by unfold Row.n; omega
  have g := last_strict u p q t
  rw [reverse_j w] at g
  unfold Strict Row.j at g
  unfold Strict Row.j short
  push_cast at g ⊢
  constructor <;> linarith only [g]

theorem values (u : Ready r) (p : 0 < ε) (q : ε ≤ radius r) :
    Values r (r.slope+ε) (r.shortSlope+ε) := by
  obtain ⟨a,b,c,d⟩ := u.interior p q
  refine ⟨a,b,c,d,fun i w => ⟨?_,?_,?_,last_strict u p q w⟩⟩
  · have h := long_strict u p q w r.den
    rw [show (r.den:ℝ)/(4*r.den)=1/4 by have := u.pos; field_simp] at h
    exact h
  · have h := long_strict u p q w (-r.den)
    rw [show ((-r.den:ℤ):ℝ)/(4*r.den)= -1/4 by push_cast; have := u.pos; field_simp] at h
    exact h
  · exact short_strict u p q w

end One

end
end EPI.Tail.Middle
