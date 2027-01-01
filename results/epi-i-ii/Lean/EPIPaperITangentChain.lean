import EPIPaperIOrdinaryPrincipal
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.FinCases

/-! Chain rule in two coordinates and the tangent derivation with respect to a transverse polynomial. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap
variable {K : Type*} [Field K] {X : Type*}
  {V : Type*} [AddCommGroup V] [Module K V]
  {W : Type*} [AddCommGroup W] [Module K W]


open BiranII
variable {H : Type*} [AddCommGroup H] [Module K H]
  {J : Type*} [AddCommGroup J] [Module K J] {k e a : ℕ}


open PowerSeries

open MvPolynomial
abbrev Forms (K : Type*) [Field K] := MvPolynomial (Fin 2) K
variable {f s g : Forms K}

def jac (f : Forms K) : Forms K →ₗ[K] Forms K :=
  (LinearMap.mulLeft K (pderiv 0 f)).comp (pderiv 1).toLinearMap -
    (LinearMap.mulLeft K (pderiv 1 f)).comp (pderiv 0).toLinearMap

theorem jac_apply (f g : Forms K) : jac f g =
    pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g := rfl

variable (φ : Forms K →ₐ[K] PowerSeries K)

theorem chain (g : Forms K) :
    PowerSeries.derivative (φ g) =
    φ (pderiv 0 g) * PowerSeries.derivative (φ (MvPolynomial.X 0)) +
    φ (pderiv 1 g) * PowerSeries.derivative (φ (MvPolynomial.X 1)) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    have q : φ (MvPolynomial.C a) = PowerSeries.C a := φ.commutes a
    rw [q,PowerSeries.derivative_C,pderiv_C,pderiv_C,map_zero,zero_mul,zero_mul,add_zero]
  | add a b ha hb =>
    simp only [map_add,ha,hb]
    ring
  | mul_X a i ha =>
    rw [map_mul,Derivation.leibniz,ha,smul_eq_mul,smul_eq_mul,pderiv_mul,pderiv_mul]
    fin_cases i <;> simp [pderiv_X] <;> ring

theorem transverse_derivative (h : φ f = 0)
    (s' : PowerSeries.derivative (φ s) = 1) (g : Forms K) :
    φ (jac f g) = φ (jac f s) * PowerSeries.derivative (φ g) := by
  have z := (chain φ f).symm
  rw [h,map_zero] at z
  have w := (chain φ s).symm.trans s'
  rw [chain φ g,jac_apply,jac_apply]
  simp only [map_sub,map_mul]
  linear_combination
    (φ (pderiv 0 s) * φ (pderiv 1 g) - φ (pderiv 1 s) * φ (pderiv 0 g)) * z -
    (φ (pderiv 0 f) * φ (pderiv 1 g) - φ (pderiv 1 f) * φ (pderiv 0 g)) * w

end
end EPI.MovingZero
