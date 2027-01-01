import EPI.ConicStarBase

/-! Regularity of the affine conic coefficients and all four initial
corrections in their common parameter. -/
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

theorem L_regular : Family (L p x y z) :=
  ((Family.alg (A:=R K) ((param K).mul (regular_const (s₃ x y z)))).mul
    (Family.fixed (axis p))).sub (Family.fixed (X 1))

theorem M_regular : Family (M p x y z) := by
  have a := ((param K).mul (regular_const (s₂ x y z))).sub (regular_const 1)
  have b := (((param K).pow 2).mul (regular_const (s₃ x y z))).sub
    ((param K).mul (regular_const (s₁ x y z)))
  exact ((Family.alg (A:=R K) a).mul (Family.fixed (axis p))).add
    ((Family.alg (A:=R K) b).mul (Family.fixed (X 1)))

theorem initial_regular : Family (initialForm p x y z) := by
  have k := ((param K).mul (regular_const (s₃ x y z))).sub (regular_const (s₁ x y z))
  exact ((Family.fixed (C (s₂ x y z)*axis p*X 1)).add
    ((Family.alg (A:=R K) k).mul (Family.fixed (X 1^2)))).sub
    (Family.fixed (C (s₃ x y z)*axis p^2))

theorem corrections_regular (j : ℕ) : Family (corrections p x y z j) := by
  match j with
  | 0 => exact initial_regular _ _ _ _
  | 1 => exact (Family.fixed (X 1)).mul (L_regular _ _ _ _)
  | 2 => exact (Family.fixed (axis p)).mul (L_regular _ _ _ _)
  | _+3 =>
    exact ((Family.fixed (axis p)).mul (M_regular p x y z)).sub
      ((Family.alg (A:=R K) (param K)).mul ((Family.fixed (X 1)).mul (L_regular p x y z)))

end Star

end
end EPI.Quartet.Conic
