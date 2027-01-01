import EPI.ImplicitSextic

/-! Remove the forced parameter factor in the equation of the moving
sextic. Evaluation at zero retains the linear term, without dividing by a scalar. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
variable {S : Type*} [CommRing S]

def line (x u : S) := C x + X * C u

theorem eval_line (x u t : S) : (line x u).eval t = x + t*u := by
  rw [line,eval_add,eval_C,eval_mul,eval_X,eval_C]

theorem eval_line_zero (x u : S) : (line x u).eval 0 = x := by
  rw [eval_line,zero_mul,add_zero]

theorem derivative_line (x u : S) : derivative (line x u) = C u := by
  rw [line,derivative_add,derivative_C,derivative_mul,derivative_X,derivative_C,
    zero_add,one_mul,mul_zero,add_zero]

def polar (w x y u v : S) := curve (C w) (line x u) (line y v)

def secant (w x y u v : S) := (polar w x y u v).divX

theorem polar_at (w x y u v t : S) :
    (polar w x y u v).eval t = curve w (x + t*u) (y + t*v) := by
  simp only [polar,curve,eval_add,eval_sub,eval_mul,eval_pow,eval_ofNat,eval_C,eval_line]

theorem secant_eq {w x y : S} (h : curve w x y = 0) (u v : S) :
    polar w x y u v = X * secant w x y u v := by
  have z : (polar w x y u v).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero,polar_at,zero_mul,zero_mul,add_zero,add_zero,h]
  simpa only [secant,z,map_zero,add_zero] using (X_mul_divX_add (polar w x y u v)).symm

theorem derivative_zero (p : S[X]) : p.divX.eval 0 = (derivative p).eval 0 := by
  rw [← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,coeff_divX,coeff_derivative,
    Nat.cast_zero,zero_add,zero_add,mul_one]

theorem secant_zero (w x y u v : S) :
    (secant w x y u v).eval 0 = partialX w x y * u + partialY w x y * v := by
  rw [secant,derivative_zero]
  simp only [polar,curve,derivative_add,derivative_sub,derivative_mul,derivative_ofNat,
    derivative_C,derivative_pow,derivative_line,Nat.cast_ofNat,Nat.reduceSub,
    eval_add,eval_sub,eval_mul,eval_pow,eval_ofNat,eval_C,eval_zero,eval_line_zero]
  unfold partialX partialY
  ring

end
end EPI.Roster.Direct
