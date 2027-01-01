import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-! The literal paired leading-coefficient normalization in Paper I
§13.3, (13.4). The geometric hypothesis is that the same coefficient
in the common pair frame gives the two prescribed unnormalized values. -/
noncomputable section
open Polynomial
open scoped Polynomial

namespace EPIPaperI.CobleLiteralPairFrameCancellation
universe u
variable {K : Type u} [Field K]

theorem derivative_at_actual_pair_factors (P H : K[X]) (a b : K)
    (hP : P = (X-C a)*(X-C b)*H) :
    P.derivative.eval a = (a-b)*H.eval a ∧ P.derivative.eval b = (b-a)*H.eval b := by
  rw [hP]
  constructor <;> simp

private theorem opposite_pair_mixed_power (a b : K) (t k : ℕ) (hk : 2*k ≤ t) :
    (a-b)^(t-2*k)*(b-a)^t = (b-a)^(t-2*k)*(a-b)^t := by
  have hs : t-2*k+2*k = t := Nat.sub_add_cancel hk
  have hp (x : K) : x^t = x^(t-2*k)*x^(2*k) := by
    exact (congrArg (fun r : ℕ => x^r) hs.symm).trans (pow_add x (t-2*k) (2*k))
  have he : (b-a)^(2*k) = (a-b)^(2*k) := by
    rw [pow_mul,pow_mul]
    have hsq : (b-a)^2 = (a-b)^2 :=
      (congrArg (fun x : K => x^2) (neg_sub a b).symm).trans (neg_sq (a-b))
    exact congrArg (fun x : K => x^k) hsq
  calc
    _ = (a-b)^(t-2*k)*((b-a)^(t-2*k)*(b-a)^(2*k)) :=
      congrArg (fun z : K => (a-b)^(t-2*k)*z) (hp (b-a))
    _ = (b-a)^(t-2*k)*((a-b)^(t-2*k)*(a-b)^(2*k)) := by rw [he]; ac_rfl
    _ = _ := congrArg (fun z : K => (b-a)^(t-2*k)*z) (hp (a-b)).symm

theorem literal_pair_leading_coefficient_divides_to_same_value
    (P H Φ : K[X]) (a b c α β : K) (t k ϖ : ℕ) (hk : 2*k ≤ t)
    (hP : P = (X-C a)*(X-C b)*H)
    (haP : P.derivative.eval a ≠ 0) (hbP : P.derivative.eval b ≠ 0)
    (haΦ : Φ.eval a ≠ 0) (hbΦ : Φ.eval b ≠ 0)
    (ha : α = c*(a-b)^(t-2*k)*(Φ.eval a)^ϖ*(H.eval a)^t)
    (hb : β = c*(b-a)^(t-2*k)*(Φ.eval b)^ϖ*(H.eval b)^t) :
    α / ((P.derivative.eval a)^t*(Φ.eval a)^ϖ) =
      β / ((P.derivative.eval b)^t*(Φ.eval b)^ϖ) := by
  have da : (P.derivative.eval a)^t*(Φ.eval a)^ϖ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ haP) (pow_ne_zero _ haΦ)
  have db : (P.derivative.eval b)^t*(Φ.eval b)^ϖ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hbP) (pow_ne_zero _ hbΦ)
  apply (div_eq_div_iff da db).2
  obtain ⟨hpa,hpb⟩ := derivative_at_actual_pair_factors P H a b hP
  rw [ha,hb,hpa,hpb,mul_pow,mul_pow]
  let F := c*(Φ.eval a)^ϖ*(Φ.eval b)^ϖ*(H.eval a)^t*(H.eval b)^t
  calc
    _ = F*((a-b)^(t-2*k)*(b-a)^t) := by dsimp only [F]; ring
    _ = F*((b-a)^(t-2*k)*(a-b)^t) :=
      congrArg (fun z : K => F*z) (opposite_pair_mixed_power a b t k hk)
    _ = _ := by dsimp only [F]; ring

end EPIPaperI.CobleLiteralPairFrameCancellation
