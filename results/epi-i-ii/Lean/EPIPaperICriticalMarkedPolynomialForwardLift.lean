import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.FinCases

/-! Forward weighted lift over a possibly nonreduced base. It uses only
finite monomial support, not division in a fraction ring. -/
open scoped BigOperators

namespace EPIPaperI.CriticalMarkedPolynomialForwardLift

open MvPolynomial

noncomputable section

def shiftToMarkedOrigin {A : Type*} [CommRing A] (q : Fin 2 → A) :
    MvPolynomial (Fin 2) A →+* MvPolynomial (Fin 2) A :=
  eval₂Hom C (fun j => X j + C (q j))

private theorem finTwo_exponent_sum (d : Fin 2 →₀ ℕ) :
    Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) = d := by
  ext j
  fin_cases j <;> simp [Finsupp.add_apply]

theorem finite_supported_eval_mem_principal_power
    {A S : Type*} [CommRing A] [CommRing S]
    (scalar : A →+* S) (y : Fin 2 → S) (u : S) (m : ℕ) (F : MvPolynomial (Fin 2) A)
    (hy : ∀ j, y j ∈ Ideal.span ({u} : Set S))
    (hzero : ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < m → F.coeff d = 0) :
    eval₂Hom scalar y F ∈ (Ideal.span ({u} : Set S)) ^ m := by
  classical
  let I : Ideal S := Ideal.span {u}
  have hterm (d : Fin 2 →₀ ℕ) (hd : d ∈ F.support) :
      eval₂Hom scalar y (monomial d (F.coeff d)) ∈ I ^ m := by
    have hw : m ≤ d 0 + d 1 :=
      Nat.le_of_not_gt fun h => (mem_support_iff.mp hd) (hzero d h)
    apply Ideal.pow_le_pow_right hw
    have hz : y 0 ^ d 0 * y 1 ^ d 1 ∈ I ^ (d 0 + d 1) := by
      rw [pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hy 0) _) (Ideal.pow_mem_pow (hy 1) _)
    have hm : (C (F.coeff d) * (X 0 : MvPolynomial (Fin 2) A) ^ d 0) * X 1 ^ d 1 =
        monomial d (F.coeff d) := by
      rw [C_mul_X_pow_eq_monomial, ← monomial_add_single, finTwo_exponent_sum]
    rw [← hm, map_mul, map_mul, map_pow, map_pow, eval₂Hom_C, eval₂Hom_X', eval₂Hom_X', mul_assoc]
    exact (I ^ (d 0 + d 1)).mul_mem_left (scalar (F.coeff d)) hz
  have hs : (∑ d ∈ F.support, eval₂Hom scalar y (monomial d (F.coeff d))) ∈ I ^ m :=
    Submodule.sum_mem _ (fun d hd => hterm d hd)
  rw [← map_sum, support_sum_monomial_coeff] at hs
  exact hs

theorem marked_polynomial_forward_from_shifted_coefficients
    {A B S : Type*} [CommRing A] [CommRing B] [CommRing S]
    (ρ : A →+* B) (scalar : B →+* S) (f : MvPolynomial (Fin 2) A →+* S)
    (hscalar : f.comp C = scalar.comp ρ)
    (q : Fin 2 → A) (u : S) (m : ℕ) (F : MvPolynomial (Fin 2) A)
    (haxes : ∀ j, f (X j - C (q j)) ∈ Ideal.span ({u} : Set S))
    (hzero : ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < m →
      ((MvPolynomial.map ρ) (shiftToMarkedOrigin q F)).coeff d = 0) :
    f F ∈ (Ideal.span ({u} : Set S)) ^ m := by
  let y : Fin 2 → S := fun j => f (X j - C (q j))
  have hC (s : A) : f (C s) = scalar (ρ s) := RingHom.congr_fun hscalar s
  have hcomp : (eval₂Hom scalar y).comp ((MvPolynomial.map ρ).comp (shiftToMarkedOrigin q)) = f := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change eval₂Hom scalar y ((MvPolynomial.map ρ) (shiftToMarkedOrigin q (C r))) = f (C r)
      rw [shiftToMarkedOrigin, eval₂Hom_C, MvPolynomial.map_C, eval₂Hom_C]
      exact (hC r).symm
    · intro j
      change eval₂Hom scalar y ((MvPolynomial.map ρ) (shiftToMarkedOrigin q (X j))) = f (X j)
      rw [shiftToMarkedOrigin, eval₂Hom_X', map_add, MvPolynomial.map_X, MvPolynomial.map_C,
        map_add, eval₂Hom_X', eval₂Hom_C]
      change f (X j - C (q j)) + scalar (ρ (q j)) = f (X j)
      rw [← hC (q j), ← map_add, sub_add_cancel]
  have hf := finite_supported_eval_mem_principal_power scalar y u m
    ((MvPolynomial.map ρ) (shiftToMarkedOrigin q F)) haxes hzero
  exact (RingHom.congr_fun hcomp F) ▸ hf

end
end EPIPaperI.CriticalMarkedPolynomialForwardLift
