import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order

/-! An actual native principal-prime order that is one on the
irreducible polynomial and zero on every nondivisible polynomial
is the multiplicity of that polynomial on every nonzero polynomial.
In particular all polynomial coordinates have nonnegative order.
This strengthens the actual same-prime readback without
assuming valuation nonnegativity of the primitive basis. -/
namespace EPI.NativePolynomialOrderMultiplicity
open AlgebraicGeometry Order
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
variable {R : Type v} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

theorem actual_native_polynomial_prime_order_multiplicity
    (F : R →+* X.functionField) (hF : Function.Injective F)
    (z : CodimensionOnePoint X) (p : R) (hp : Irreducible p)
    (hpOrd : X.ord (F p) z = 1)
    (hOther : ∀ c : R, ¬ p ∣ c → X.ord (F c) z = 0)
    (a : R) (ha : a ≠ 0) :
    X.ord (F a) z = (multiplicity p a : ℤ) := by
  have hfin : FiniteMultiplicity p a := hp.prime.finiteMultiplicity_iff_ne_zero.mpr ha
  obtain ⟨b,hEq,hb⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  have hpNZ : F p ≠ 0 := (map_ne_zero_iff F hF).mpr hp.ne_zero
  have hbNZ : F b ≠ 0 := (map_ne_zero_iff F hF).mpr (fun he => hb (he.symm ▸ dvd_zero p))
  calc
    _ = X.ord (F p ^ multiplicity p a * F b) z := by
      have he := congrArg (fun r : R => X.ord (F r) z) hEq
      rw [map_mul,map_pow] at he
      exact he
    _ = X.ord (F p ^ multiplicity p a) z + X.ord (F b) z :=
      X.ord_mul (pow_ne_zero _ hpNZ) hbNZ
    _ = _ := by rw [X.ord_pow,hpOrd,hOther b hb,mul_one,add_zero]

theorem actual_native_polynomial_prime_order_nonnegative
    (F : R →+* X.functionField) (hF : Function.Injective F)
    (z : CodimensionOnePoint X) (p : R) (hp : Irreducible p)
    (hpOrd : X.ord (F p) z = 1)
    (hOther : ∀ c : R, ¬ p ∣ c → X.ord (F c) z = 0)
    (a : R) : 0 ≤ X.ord (F a) z := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [actual_native_polynomial_prime_order_multiplicity F hF z p hp hpOrd hOther a ha]
    exact Int.natCast_nonneg _

end
end EPI.NativePolynomialOrderMultiplicity
