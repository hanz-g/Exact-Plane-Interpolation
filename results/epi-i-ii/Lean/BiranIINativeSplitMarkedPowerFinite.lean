import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.Algebra.Polynomial.Monic

/-! Exact thickening of a split section of a finite-type algebra.
Every class in A/(ker r)^n differs from its prescribed scalar by
a nilpotent, hence is integral using the literal monic polynomial
(X - r(a))^n. Finite type and integrality give an actual finite
R-module, including n=0. No field, étale, or numerical rank assumption. -/
namespace BiranII.NativeSplitMarkedPowerFinite
open Polynomial
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_split_marked_power_finite
    (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] (r : A →ₐ[R] R) (n : ℕ) :
    Module.Finite R (A ⧸ (RingHom.ker r.toRingHom)^n) := by
  let J := (RingHom.ker r.toRingHom)^n
  let Q := A ⧸ J
  let _ : Algebra.FiniteType R Q := inferInstanceAs (Algebra.FiniteType R (A ⧸ J))
  let _ : Algebra.IsIntegral R Q := ⟨fun x => by
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨(Polynomial.X - Polynomial.C (r b))^n, (Polynomial.monic_X_sub_C (r b)).pow n,?_⟩
    change Polynomial.aeval (Ideal.Quotient.mk J b)
      ((Polynomial.X - Polynomial.C (r b))^n) = 0
    rw [map_pow,map_sub,Polynomial.aeval_X,Polynomial.aeval_C]
    have hMem : b - algebraMap R A (r b) ∈ RingHom.ker r.toRingHom := by
      rw [RingHom.mem_ker]
      change r (b - algebraMap R A (r b)) = 0
      rw [map_sub,r.commutes,Algebra.algebraMap_self_apply,sub_self]
    change (Ideal.Quotient.mk J b - Ideal.Quotient.mk J (algebraMap R A (r b)))^n = 0
    rw [← map_sub,← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hMem n)⟩
  exact Algebra.IsIntegral.finite

end
end BiranII.NativeSplitMarkedPowerFinite
