import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.Algebra.Polynomial.Monic

/-! A genuine finite-residue marked thickening over a coefficient ring.
Unlike the split-section case, the mark target B need only be a
finite R-algebra (e.g. k over k[[τ]] via the closed residue map).
A monic polynomial annihilating r(b) lifts to a polynomial whose
n-th power annihilates b in A/(ker r)^n. No section, rank or field
assumption. -/
namespace BiranII.NativeFiniteResidueMarkedPowerFinite
open Polynomial
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_finite_residue_marked_power_finite
    (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra.FiniteType R A] [Module.Finite R B]
    (r : A →ₐ[R] B) (n : ℕ) :
    Module.Finite R (A ⧸ (RingHom.ker r.toRingHom)^n) := by
  let J := (RingHom.ker r.toRingHom)^n
  let Q := A ⧸ J
  let _ : Algebra.FiniteType R Q := inferInstanceAs (Algebra.FiniteType R (A ⧸ J))
  let _ : Algebra.IsIntegral R Q := ⟨fun x => by
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨F,hF,hzero⟩ := IsIntegral.of_finite R (r b)
    refine ⟨F^n,hF.pow n,?_⟩
    change Polynomial.aeval (Ideal.Quotient.mk J b) (F^n) = 0
    rw [map_pow]
    have hMem : Polynomial.aeval b F ∈ RingHom.ker r.toRingHom := by
      rw [RingHom.mem_ker]
      change r (Polynomial.aeval b F) = 0
      rw [← Polynomial.aeval_algHom_apply]
      simpa only [Polynomial.aeval_def] using hzero
    let q := Ideal.Quotient.mkₐ R J
    change (Polynomial.aeval (q b) F)^n = 0
    rw [Polynomial.aeval_algHom_apply,← map_pow]
    change Ideal.Quotient.mk J ((Polynomial.aeval b F)^n) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hMem n)⟩
  exact Algebra.IsIntegral.finite

end
end BiranII.NativeFiniteResidueMarkedPowerFinite
