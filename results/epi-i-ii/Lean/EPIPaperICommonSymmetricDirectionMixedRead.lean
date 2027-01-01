import EPIPaperICommonSymmetricDirectionMixed

/-! The mixed word is read by one binomial. In particular there are no higher order error terms in the first lost factor -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
universe u v
open Polynomial
variable {A : Type u} [CommRing A] {J : Ideal A} {u₀ : ℕ → ℕ}
variable {k m d : ℕ} {p : A[X]}

open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
variable {V : ModuleCat.{u} A}


theorem mixed_coeff (x r : A) (l i : ℕ) (hi : i ≤ l) :
    ((C x + X*C r)^l).coeff i = r^i * x^(l-i) * (l.choose i : A) := by
  rw [add_comm,add_pow,finsetSum_coeff]
  simp only [mul_pow,← C_eq_natCast,← C_pow,coeff_mul_C]
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)),
    coeff_X_pow_self,one_mul]
  intro j _ h
  rw [coeff_X_pow,ite_eq_right (Ne.symm h),zero_mul,zero_mul,zero_mul]

theorem mixed_target (b c : Module.Basis Bool A V) (a : A) (k l i : ℕ) (hi : i ≤ l) :
    (write c (k+l)).symm (mixedWord b c a k l) ⟨i+k,by omega⟩ =
    a * (c.repr (b false) true ^ i * c.repr (b false) false ^ (l-i) * (l.choose i : A)) := by
  rw [← coeff_of_form ((write c (k+l)).symm (mixedWord b c a k l))]
  change (form (algebraMap A A[X]) 1 X _).coeff (i+k) = _
  rw [← substPair_value,LinearEquiv.apply_symm_apply]
  change (substPair c 1 (X : A[X])
    (a • (SymmetricAlgebra.ι A V (c true)^k * SymmetricAlgebra.ι A V (b false)^l))).coeff (i+k) = _
  rw [Algebra.smul_def,map_mul,AlgHom.commutes,map_mul,map_pow,map_pow,
    pair_expression c (b false),substPair_basis]
  change (C a * (X^k * _)).coeff (i+k) = _
  rw [coeff_C_mul,coeff_X_pow_mul,mixed_coeff _ _ _ _ hi]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
