import EPI.TailCoordinates

/-! Both terms of I (11.4) are integral classes, with the claimed coordinates and degree on each test curve. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

namespace Class

def fastCurve : Class := ⟨67,23,fun _ => 21⟩
def slowCurve : Class := ⟨6,1,fun _ => 2⟩

variable (d m a b : ℤ)

theorem frame : (term d m a b).Frame (ell d m a) (s d m a b) (κ d m a b) := by
  constructor <;> simp only [term,ell,s,κ] <;> intros <;> ring

theorem fast_frame :
    (term d m (a+1) b).Frame (ell d m a-4) (s d m a b-14) (κ d m a b-11) := by
  constructor <;> simp only [term,ell,s,κ] <;> intros <;> ring

theorem slow_frame :
    (term d m a (b+1)).Frame (ell d m a) (s d m a b-3) (κ d m a b-1) := by
  constructor <;> simp only [term,ell,s,κ] <;> intros <;> ring

theorem fast_intersection : (term d m a b).inner fastCurve = tf d m a b := by
  simp only [term,fastCurve,inner,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,tf,e]
  ring

theorem slow_intersection : (term d m a b).inner slowCurve = ts d m a b := by
  simp only [term,slowCurve,inner,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,ts,x,EPI.Sextic.x]
  ring

theorem euler_term : 1+((term d m a b).sq-(term d m a b).k)/2 = χ d m+δ d m a b :=
  (frame d m a b).euler.trans (difference d m a b).symm

end Class

end
end EPI.Tail
