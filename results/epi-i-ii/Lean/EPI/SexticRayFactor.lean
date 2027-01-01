import EPI.DirectionsGluing

/-! Part II §9, a sextic with two odd quartets. A useful three-point
line test including repeated orders at the first point. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap EPI.Plane EPIShared.ActualAtSitesMatrix
namespace Sextic
variable {p q r : K × K} {i j n : ℕ}

theorem zero_constant (h : f.totalDegree ≤ 0) (e : f ∈ markedIdeal p) : f = 0 := by
  have v := eval_zero p e
  rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h),eval_C] at v
  rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h),v,map_zero]

theorem decrease (a : area p q r ≠ 0) (h : (eqn p q * f).totalDegree ≤ n+1) :
    f.totalDegree ≤ n := by
  by_cases z : f = 0
  · simp [z]
  rw [totalDegree_mul_of_isDomain (PlaneLine.nonzero a) z,PlaneLine.degree a] at h
  omega

theorem triple [CharZero K] (a : p ≠ q) (h : f.totalDegree ≤ m+1)
    (u : f ∈ markedIdeal p ^ m) (v : f ∈ markedIdeal q)
    (w : f ∈ markedIdeal (atTime p q 2)) : eqn p q ∣ f := by
  obtain ⟨l,e⟩ := PlaneLine.critical u (show f ∈ markedIdeal q ^ 1 by simpa) h
  have z := eval_zero _ w
  rw [← PlaneLine.value,e,PlaneLine.product,Polynomial.eval_mul,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_sub,
    Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_C,Polynomial.eval_C] at z
  have t : l = 0 := by
    apply (mul_eq_zero.mp z).resolve_left
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  exact PlaneLine.factor a _ (by rw [e,t,map_zero,mul_zero])

theorem retain (a : area p q r ≠ 0) (e : eqn p q * f ∈ markedIdeal r) :
    f ∈ markedIdeal r := by simpa using (off (f:=f) a 1).mp (by simpa using e)

end Sextic

end
end EPI.Quartet
