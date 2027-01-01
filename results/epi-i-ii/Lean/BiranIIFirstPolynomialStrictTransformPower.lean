import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.Algebra.Polynomial.Inductions

/-! Degreewise kernel in the strict component comparison. This is not
a flat specialization: the degree-n kernel differs from τ J^n. -/
namespace BiranII.FirstPolynomialStrictTransformPower
open Polynomial
set_option autoImplicit false

private theorem pow_center_split {B : Type*} [CommRing B] (M T : Ideal B) (n : ℕ) :
    (M ⊔ T) ^ (n + 1) = M ^ (n + 1) ⊔ T * (M ⊔ T) ^ n := by
  let J : Ideal B := M ⊔ T
  have hM : M ≤ J := le_sup_left
  have hT : T ≤ J := le_sup_right
  change J ^ (n + 1) = M ^ (n + 1) ⊔ T * J ^ n
  induction n with
  | zero => simp [J]
  | succ n hn =>
    apply le_antisymm
    · calc
        J ^ (n + 1 + 1) = J ^ (n + 1) * J := pow_succ J (n + 1)
        _ = (M ^ (n + 1) ⊔ T * J ^ n) * J := congrArg (fun Q : Ideal B => Q * J) hn
        _ ≤ M ^ (n + 1 + 1) ⊔ T * J ^ (n + 1) := by
          rw [Ideal.sup_mul]
          apply sup_le
          · change M ^ (n + 1) * (M ⊔ T) ≤ _
            rw [Ideal.mul_sup]
            apply sup_le
            · exact (pow_succ M (n + 1)).symm.le.trans le_sup_left
            · calc
                M ^ (n + 1) * T = T * M ^ (n + 1) := mul_comm _ _
                _ ≤ T * J ^ (n + 1) := Ideal.mul_mono le_rfl (Ideal.pow_right_mono hM _)
                _ ≤ _ := le_sup_right
          · calc
              (T * J ^ n) * J = T * (J ^ n * J) := mul_assoc _ _ _
              _ = T * J ^ (n + 1) := congrArg (fun Q : Ideal B => T * Q) (pow_succ J n).symm
              _ ≤ _ := le_sup_right
    · apply sup_le
      · exact Ideal.pow_right_mono hM _
      · exact (Ideal.mul_mono hT le_rfl).trans ((mul_comm J (J ^ (n + 1))).trans (pow_succ J (n + 1)).symm).le

theorem first_polynomial_center_degree_kernel {A : Type*} [CommRing A]
    (m : Ideal A) (n : ℕ) :
    let T := Ideal.span ({(X : Polynomial A)} : Set (Polynomial A))
    let J := m.map (C : A →+* Polynomial A) ⊔ T
    J ^ (n + 1) ⊓ RingHom.ker (constantCoeff : Polynomial A →+* A) = T * J ^ n := by
  intro T J
  let M := m.map (C : A →+* Polynomial A)
  have hJ : J = M ⊔ T := rfl
  have hx : RingHom.ker (constantCoeff : Polynomial A →+* A) = T := Polynomial.ker_constantCoeff
  have hT : T ≤ J := by rw [hJ]; exact le_sup_right
  have hM : M ≤ J := by rw [hJ]; exact le_sup_left
  have hsplit : J ^ (n + 1) = M ^ (n + 1) ⊔ T * J ^ n := by
    simpa only [hJ] using pow_center_split M T n
  apply le_antisymm
  · intro f hf
    have hfc : constantCoeff f = 0 := hf.2
    have hf' : f ∈ M ^ (n + 1) ⊔ T * J ^ n := by
      rw [← hsplit]
      exact hf.1
    obtain ⟨b, hb, d, hd, he⟩ := Submodule.mem_sup.mp hf'
    obtain ⟨e, heJ, rfl⟩ := Ideal.mem_span_singleton_mul.mp hd
    have hb0 : b.coeff 0 = 0 := by
      have h := congrArg (constantCoeff : Polynomial A →+* A) he
      rw [hfc] at h
      simpa only [map_add, map_mul, constantCoeff_apply, coeff_X_zero, zero_mul, add_zero] using h
    have hD : b.divX ∈ M ^ (n + 1) := by
      change b.divX ∈ (m.map C) ^ (n + 1)
      rw [← Ideal.map_pow]
      apply Ideal.mem_map_C_iff.mpr
      intro j
      rw [Polynomial.coeff_divX]
      have hb' : b ∈ (m ^ (n + 1)).map (C : A →+* Polynomial A) := by
        rw [Ideal.map_pow]
        exact hb
      exact Ideal.mem_map_C_iff.mp hb' (j + 1)
    have hD' : b.divX ∈ J ^ n :=
      ((Ideal.pow_right_mono hM _).trans (Ideal.pow_le_pow_right (Nat.le_succ n))) hD
    have hxb : (X : Polynomial A) * b.divX = b := by
      simpa only [hb0, Polynomial.C_0, add_zero] using Polynomial.X_mul_divX_add b
    apply Ideal.mem_span_singleton_mul.mpr
    refine ⟨b.divX + e, (J ^ n).add_mem hD' heJ, ?_⟩
    rw [mul_add, hxb]
    exact he
  · apply le_inf
    · exact (Ideal.mul_mono hT le_rfl).trans ((mul_comm J (J ^ n)).trans (pow_succ J n).symm).le
    · exact Ideal.mul_le_left.trans hx.symm.le

end BiranII.FirstPolynomialStrictTransformPower
