import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-! Exact polynomial evaluation along a graph displaced by θ w²,
with remainders inside w³, over any ring. No analytic limit or
formal-series composition is needed for the leading terms. -/
noncomputable section
namespace EPI.CoblePolynomialBranchLeadingRemainders
open Polynomial
set_option autoImplicit false
universe u v
variable {K : Type u} [CommRing K] {R : Type v} [CommRing R]

theorem eval₂_linear_remainder (f : K →+* R) (P : K[X]) (x y : R) :
    ∃ r : R, P.eval₂ f (x+y) =
      P.eval₂ f x + P.derivative.eval₂ f x*y+y^2*r := by
  obtain ⟨c,hc⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add (P.map f) x y
  refine ⟨c,?_⟩
  simp only [Polynomial.derivative_map,Polynomial.eval_map] at hc
  rw [← hc]
  ring

theorem eval₂_at_linear_displacement (f : K →+* R) (P : K[X]) (a : K) (w r : R) :
    ∃ c : R, P.eval₂ f (f a+w*r) = f (P.eval a)+w*c := by
  obtain ⟨c,hc⟩ := eval₂_linear_remainder f P (f a) (w*r)
  simp only [Polynomial.eval₂_at_apply] at hc
  refine ⟨f (P.derivative.eval a)*r+w*r^2*c,?_⟩
  rw [hc]
  ring

theorem root_eval₂_square_leading (f : K →+* R) (P : K[X]) (a : K)
    (ha : P.eval a = 0) (w : R) :
    ∃ c : R, (P.eval₂ f (f a+w))^2 = w^2 * (f (P.derivative.eval a)^2) + w^3*c := by
  obtain ⟨r,hr⟩ := eval₂_linear_remainder f P (f a) w
  simp only [Polynomial.eval₂_at_apply,ha,map_zero,zero_add] at hr
  refine ⟨2*f (P.derivative.eval a)*r+w*r^2,?_⟩
  rw [hr]
  ring

theorem graph_shift_eval₂_first_order (f : K →+* R) (P : K[X])
    (a : K) (w θ : R) :
    ∃ c : R,
      P.eval₂ f ((f a+w)^2+θ*w^2) =
        P.eval₂ f ((f a+w)^2)+w^2*θ*f (P.derivative.eval (a^2))+w^3*c := by
  obtain ⟨r,hr⟩ := eval₂_linear_remainder f P ((f a+w)^2) (θ*w^2)
  have hy : (f a+w)^2 = f (a^2)+w*(2*f a+w) := by rw [map_pow]; ring
  obtain ⟨c,hc⟩ := eval₂_at_linear_displacement f P.derivative (a^2) w (2*f a+w)
  rw [← hy] at hc
  refine ⟨θ*c+w*θ^2*r,?_⟩
  rw [hr,hc]
  ring

end EPI.CoblePolynomialBranchLeadingRemainders
