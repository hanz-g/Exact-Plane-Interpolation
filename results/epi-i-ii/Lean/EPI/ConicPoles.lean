import EPI.ConicMonomials

/-! Move the regular unit into the next term. With this convention the
only singular factors are exact powers of the common parameter t. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar
variable {e : ℕ}
namespace Seed
variable (s : Seed K e) {j : ℕ}

theorem lift_pole (m j : ℕ) (h : j ≤ degree e m) :
    ∃ y : K → R K, Family y ∧
      (∀ᶠ t in cofinite, Lift (s.a t) (s.b t) (s.c t) (s.d t) e m
        (s.mono m j) ((t^(m-j))⁻¹ • y t)) ∧
      (j < m → y 0 = ((s.unit 0)⁻¹)^(m-j) • s.limit m j) := by
  obtain ⟨z,r,l,w⟩ := s.good m j h
  refine ⟨_,Family.scale ((s.regular.inv s.nonzero).pow (m-j)) r,?_,?_⟩
  · have nz : ∀ᶠ t : K in cofinite, t ≠ 0 := (Set.finite_singleton 0).compl_mem_cofinite
    filter_upwards [l,s.regular.nonzero s.nonzero,nz] with t y a b
    have q := (y.smul ((s.unit t)⁻¹^(m-j))).smul ((t^(m-j))⁻¹)
    have zt : s.scaled m j t = ((t*s.unit t)^(m-j)) • s.mono m j := by
      rw [scaled,delta,smul_eq_C_mul,map_pow]
    have f : (t^(m-j))⁻¹ • ((s.unit t)⁻¹^(m-j) • s.scaled m j t) = s.mono m j := by
      rw [zt,smul_smul,smul_smul,inv_pow,← mul_inv,← mul_pow,
        inv_mul_cancel₀ (pow_ne_zero _ (mul_ne_zero b a)),one_smul]
    rw [f] at q
    exact q
  · intro p
    exact congrArg _ (w p)

end Seed

end
end EPI.Quartet.Conic
