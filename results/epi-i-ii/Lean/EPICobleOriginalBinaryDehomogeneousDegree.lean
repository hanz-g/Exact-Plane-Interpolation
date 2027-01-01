import EPIPaperISexticOriginalY0SubstitutionKernel
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FinCases

/-! Literal restriction [X:Z]=[y:1] of any homogeneous binary polynomial.
Degree does not grow, and on one fixed grade no nonzero polynomial
can disappear. This avoids a new projective Bézout dependency. -/
noncomputable section
namespace EPI.CobleOriginalBinaryDehomogeneousDegree
open EPIPaperISexticProj
open scoped BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]

abbrev dehom : Poly K →+* Polynomial K :=
  paramPolynomial (Polynomial.C : K →+* Polynomial K) Polynomial.X

private theorem dehom_monomial (m : Fin 2 →₀ ℕ) (a : K) :
    dehom K (MvPolynomial.monomial m a) = Polynomial.monomial (m 0) a := by
  change MvPolynomial.eval₂Hom Polynomial.C (paramCoords (Polynomial.X : Polynomial K))
    (MvPolynomial.monomial m a) = _
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_two]
  have h₀ : paramCoords (Polynomial.X : Polynomial K) (0 : Fin 2) = Polynomial.X := rfl
  have h₁ : paramCoords (Polynomial.X : Polynomial K) (1 : Fin 2) = 1 := rfl
  rw [h₀,h₁,one_pow,mul_one]
  exact Polynomial.C_mul_X_pow_eq_monomial

private theorem dehom_support_sum (p : Poly K) :
    dehom K p = ∑ m ∈ p.support, Polynomial.monomial (m 0) (p.coeff m) := by
  calc
    _ = dehom K (∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m)) :=
      congrArg (dehom K) p.as_sum
    _ = _ := by simp only [map_sum,dehom_monomial]

private theorem exponent_sum (p : Poly K) {n : ℕ} (hp : p.IsHomogeneous n)
    (m : Fin 2 →₀ ℕ) (hm : m ∈ p.support) : m 0 + m 1 = n := by
  have h := hp (MvPolynomial.mem_support_iff.mp hm)
  simpa [Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_two] using h

theorem dehom_natDegree_le (p : Poly K) {n : ℕ} (hp : p.IsHomogeneous n) :
    (dehom K p).natDegree ≤ n := by
  rw [dehom_support_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le p.support _ (fun m hm => ?_)
  exact (Polynomial.natDegree_monomial_le _).trans (by
    have h := exponent_sum K p hp m hm
    omega)

theorem dehom_nonzero (p : Poly K) {n : ℕ} (hp : p.IsHomogeneous n) (hz : p ≠ 0) :
    dehom K p ≠ 0 := by
  classical
  obtain ⟨m,hm⟩ := Finset.ne_empty_iff_nonempty.mp
    (fun h => hz (MvPolynomial.support_eq_empty.mp h))
  have he : (dehom K p).coeff (m 0) = p.coeff m := by
    let C := Polynomial.lcoeff K (m 0)
    change C (dehom K p) = p.coeff m
    rw [dehom_support_sum,map_sum]
    rw [Finset.sum_eq_single_of_mem m hm]
    · exact Polynomial.coeff_monomial_same (m 0) (p.coeff m)
    · intro v hv hvm
      apply Polynomial.coeff_monomial_of_ne
      intro hzero
      apply hvm
      have hm' := exponent_sum K p hp m hm
      have hv' := exponent_sum K p hp v hv
      have hone : v 1 = m 1 := by omega
      apply Finsupp.ext
      intro j
      fin_cases j
      · exact hzero.symm
      · exact hone
  intro h
  exact (MvPolynomial.mem_support_iff.mp hm) (he.symm.trans (by rw [h,Polynomial.coeff_zero]))

end EPI.CobleOriginalBinaryDehomogeneousDegree
