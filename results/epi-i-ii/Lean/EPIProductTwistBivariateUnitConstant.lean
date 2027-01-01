import Mathlib.Algebra.Polynomial.Degree.Units
import EPIProductTwistCoefficientBox

/-! Units of the ENTIRE affine polynomial cell K[y][z] are exactly
nonzero constants from K. Multiplication by such a unit preserves the
literal rectangular support of the bivariate polynomial coefficient.
No localizations or rational coordinate changes are used. -/
noncomputable section
namespace EPI.ProductTwistCoefficientBox
open scoped Polynomial
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]

theorem actual_bivariate_unit_is_base_constant (u : (K[X])[X]) (hu : IsUnit u) :
    ∃ c : K, c≠0 ∧ u=Polynomial.C (Polynomial.C c) := by
  obtain ⟨p,hp,hp'⟩ := Polynomial.isUnit_iff.mp hu
  obtain ⟨c,hc,hc'⟩ := Polynomial.isUnit_iff.mp hp
  exact ⟨c,hc.ne_zero,hp'.symm.trans (congrArg Polynomial.C hc'.symm)⟩

theorem coefficientBox_mul_actual_bivariate_unit (h q : ℕ) (p u : (K[X])[X])
    (hp : p∈coefficientBox K h q) (hu : IsUnit u) :
    u*p∈coefficientBox K h q := by
  obtain ⟨c,_,hc⟩ := actual_bivariate_unit_is_base_constant K u hu
  apply (mem_coefficientBox_iff K _).mpr
  intro i j hij
  rw [hc,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,(mem_coefficientBox_iff K p).mp hp i j hij,mul_zero]

end EPI.ProductTwistCoefficientBox
