import BiranIIOriginalFirstNativeExceptionalInversePower

/-! In the actual Rees ring the homogeneous representative of a member
of the ideal power times the native inverse-pivot fraction is the
same original degree-zero coefficient, not its pivot-scaled value. -/
namespace BiranII.NativeReesWeightedCoefficientCancel
open AlgebraicGeometry reesAlgebra Polynomial
universe u
set_option autoImplicit false
noncomputable section

theorem native_rees_weighted_coefficient_cancel
    {R : Type u} [CommRing R] (J : Ideal R) {a : R} (ha : a ∈ J)
    (S : Submonoid (reesAlgebra J)) (hS : monomialDegreeOne ha ∈ S)
    (n : ℕ) (s : ↥(J ^ n)) :
    let F : reesAlgebra J := ⟨monomial n s.val,reesAlgebra.monomial_mem.mpr s.property⟩
    let f : S := ⟨monomialDegreeOne ha,hS⟩
    Localization.mk F (1 : S) *
      (Localization.mk (gradeZeroEquiv J a : reesAlgebra J) f)^n =
      Localization.mk (gradeZeroEquiv J s.val : reesAlgebra J) 1 := by
  intro F f
  rw [Localization.mk_pow,Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  apply Subtype.ext
  simp only [Submonoid.coe_one,SubmonoidClass.coe_pow,Subalgebra.coe_mul,
    coe_gradeZeroEquiv,one_mul]
  change monomial n s.val * (Polynomial.C a)^n =
    (monomial 1 a)^n * Polynomial.C s.val
  calc
    _ = monomial n (s.val * a^n) := by rw [← map_pow Polynomial.C,monomial_mul_C]
    _ = monomial n (a^n * s.val) := by rw [mul_comm]
    _ = _ := by rw [monomial_pow,one_mul,monomial_mul_C]

end
end BiranII.NativeReesWeightedCoefficientCancel
