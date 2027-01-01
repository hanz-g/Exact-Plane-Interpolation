import EPI.ConicStarPosition

/-! The four cubic base lifts. In the only division by the parameter
the numerator of the second homogeneous term is exactly divisible. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar EPI.Matching
variable {r : K}

namespace Star
variable (p x y z t : K)

def initialForm : R K :=
  C (s₂ x y z)*axis p*X 1 + C (t*s₃ x y z-s₁ x y z)*X 1^2 - C (s₃ x y z)*axis p^2

def corrections : ℕ → K → R K
  | 0 => initialForm p x y z
  | 1 => fun r => X 1*L p x y z r
  | 2 => fun r => axis p*L p x y z r
  | _ => fun r => axis p*M p x y z r-C r*(X 1*L p x y z r)

theorem base_identity : X 1*M p x y z t - axis p*L p x y z t = C t*initialForm p x y z t := by
  simp only [M,L,initialForm,map_sub,map_mul,map_one,map_pow]
  ring

theorem base_lift (ht : t ≠ 0) (j : ℕ) (hj : j ≤ degree 1 0) :
    Lift (origin p) (point p x y z t) (point p y z x t) (point p z x y t) 1 0
      (axis p^j*X 1^(degree 1 0-j)) (corrections p x y z j t) := by
  have k := first p x y z t
  have h := second p x y z t
  have a := k.star (axis_hom p) (axis_eval p 0 0)
  have b := k.star (isHomogeneous_X K (1:Fin 2)) (y_eval p 0 0)
  have c := h.star (axis_hom p) (axis_eval p 0 0)
  have d := h.star (isHomogeneous_X K (1:Fin 2)) (y_eval p 0 0)
  change j ≤ 3 at hj
  interval_cases j
  · have w := (d.sub a).cmul t⁻¹
    rw [base_identity,← mul_assoc,← map_mul,inv_mul_cancel₀ ht,map_one,one_mul] at w
    have e : X 1*V p t-axis p*U p = C t*X 1^3 := by unfold V U;ring
    rw [e,← mul_assoc,← map_mul,inv_mul_cancel₀ ht,map_one,one_mul] at w
    rw [pow_zero,one_mul]
    exact w
  · convert b using 1 <;> try rfl
    change axis p^1*X 1^2 = _
    unfold U;ring
  · convert a using 1 <;> try rfl
    change axis p^2*X 1^1 = _
    unfold U;ring
  · convert c.sub (b.cmul t) using 1 <;> try rfl
    change axis p^3*X 1^0 = _
    unfold U V;ring

end Star

end
end EPI.Quartet.Conic
