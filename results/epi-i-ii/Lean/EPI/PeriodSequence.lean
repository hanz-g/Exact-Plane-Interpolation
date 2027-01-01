import EPI.PeriodSweep
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The scaled symmetric powers satisfy a second-order recurrence in the residue ring. The inverse and both initial conditions are checked literally. -/
namespace EPI.Period
noncomputable section
set_option autoImplicit false
namespace Residue

abbrev R := ZMod modulus

def a : R := (sample:R)^2
def b : R := (recip:R)^2

def term (j : ℕ) : R := factor * (a^j + b^j)

theorem invert : (sample:R) * recip = 1 := by decide +kernel
theorem pair : a*b = 1 := by rw [a,b,← mul_pow,invert,one_pow]
theorem add : (mult:R) = a+b := by decide +kernel
theorem unit : (factor:R)*(a+b)^2 = 1 := by decide +kernel
theorem center_eq : (center:R) = factor*2 := by decide +kernel
theorem start₂ : (s₂:R) = term 2 := by decide +kernel
theorem start₃ : (s₃:R) = term 3 := by decide +kernel

theorem recurrence (j : ℕ) : term (j+2) = (mult:R)*term (j+1)-term j := by
  unfold term
  rw [add,pow_succ,pow_succ b,pow_succ,pow_succ b]
  linear_combination - (factor:R)*(a^j+b^j) * pair

theorem step_cast {x y : ℕ} (h : x < modulus) :
    (step x y:R) = (mult:R)*y-x := by
  rw [step,ZMod.natCast_mod,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_mul,
    ZMod.natCast_self,add_zero]

def State (j x y : ℕ) := x < modulus ∧ y < modulus ∧
    (x:R) = term j ∧ (y:R) = term (j+1)

theorem initial : State 2 s₂ s₃ :=
  ⟨by decide,by decide,start₂,start₃⟩

theorem State.next {j x y : ℕ} (h : State j x y) : State (j+1) y (step x y) := by
  refine ⟨h.2.1,Nat.mod_lt _ (by decide : 0 < modulus),h.2.2.2,?_⟩
  rw [step_cast h.1,h.2.2.1,h.2.2.2,recurrence j]

end Residue

end
end EPI.Period
