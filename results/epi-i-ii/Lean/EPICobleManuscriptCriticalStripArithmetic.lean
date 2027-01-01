import Lean.Elab.Tactic.Omega

/-! Literal arithmetic in Paper I §13.1, retaining the signed u. The actual geometric degree and
graph exponents use natural cutoffs, but u can be negative. No assertion of a numerical rank. -/
namespace EPI.CobleManuscriptArithmetic
set_option autoImplicit false

def r (d m : Nat) : Int := 19*(d : Int)-60*(m : Int)
def x (d m : Nat) : Int := 19*(m : Int)-6*(d : Int)
def r2 (d m : Nat) : Int := 19*r d m-60*x d m
def x2 (d m : Nat) : Int := 19*x d m-6*r d m
def s (d m : Nat) : Int := r d m / 6
def h (d m : Nat) : Nat := (2*s d m).toNat
def t (d m : Nat) : Nat := (x d m+2*s d m).toNat
def p (d m : Nat) : Nat := (r2 d m / 6).toNat
def u (d m : Nat) : Int := 2*(h d m : Int)-(t d m : Int)
abbrev q (d : Nat) : Nat := d/6
abbrev varpi (d : Nat) : Nat := d%6

theorem s_formula (d m : Nat) : s d m = 3*(d : Int)-10*(m : Int)+(q d : Int) := by
  unfold s r q
  omega

theorem r2_floor_formula (d m : Nat) : r2 d m / 6 = (q d : Int)-20*x d m := by
  unfold r2 r x q
  omega

theorem original_critical_strip_arithmetic (d m : Nat) (hx : 0 ≤ x d m)
    (hr : 0 < r d m) (hr2 : 0 < r2 d m) :
    (h d m : Int) = 6*(d : Int)+20*(t d m : Int)-38*(q d : Int) ∧
    m+t d m=2*q d ∧
    (t d m : Int)=2*(h d m : Int)-u d m ∧
    p d m+20*t d m=q d+20*h d m ∧
    (h d m : Int)+2*(p d m : Int)-20*u d m=6*(varpi d : Int) ∧
    u d m-2*(p d m : Int)=x2 d m ∧
    r d m-6*s d m=(varpi d : Int) ∧
    d=6*q d+varpi d ∧ varpi d < 6 := by
  have hs : 0 ≤ s d m := by unfold s; omega
  have hp : 0 ≤ r2 d m/6 := by omega
  have hh : (h d m : Int) = 2*s d m := Int.toNat_of_nonneg (by omega)
  have ht : (t d m : Int) = x d m+2*s d m := Int.toNat_of_nonneg (by omega)
  have hpc : (p d m : Int) = r2 d m/6 := Int.toNat_of_nonneg hp
  have hsf := s_formula d m
  have hpf := r2_floor_formula d m
  unfold u x2
  unfold x r at *
  dsimp only [q,varpi] at *
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

end EPI.CobleManuscriptArithmetic
