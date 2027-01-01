import EPICobleOppositeHomogeneousRuling

/-! The ordinary binary monomial coefficient array is uniquely indexed by
the exponent of the first variable. This does not assume an expansion
of a previously chosen section. -/
noncomputable section
namespace EPI.CobleOppositeRuling
open MvPolynomial
open scoped BigOperators
set_option autoImplicit false
universe u
variable {L : Type u} [Field L]

def binaryCoeffExponent (h : ℕ) (j : Fin (h+1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 j.val + Finsupp.single 1 (h-j.val)

private theorem binaryCoeffExponent_zero (h : ℕ) (j : Fin (h+1)) :
    binaryCoeffExponent h j 0 = j.val := by simp [binaryCoeffExponent]

private theorem binaryCoeffExponent_one (h : ℕ) (j : Fin (h+1)) :
    binaryCoeffExponent h j 1 = h-j.val := by simp [binaryCoeffExponent]

theorem binaryCoeffExponent_injective (h : ℕ) : Function.Injective (binaryCoeffExponent h) := by
  intro i j e
  apply Fin.ext
  exact (binaryCoeffExponent_zero h i).symm.trans
    ((congrArg (fun m : Fin 2 →₀ ℕ => m 0) e).trans (binaryCoeffExponent_zero h j))

private theorem binaryCoeffExponent_sum (h : ℕ) (j : Fin (h+1)) :
    binaryCoeffExponent h j 0 + binaryCoeffExponent h j 1 = h := by
  rw [binaryCoeffExponent_zero,binaryCoeffExponent_one]
  have hj := j.isLt
  omega

theorem binaryForm_eq_sum_its_monomials (h : ℕ) (q : BinaryForm L h) :
    q.val = ∑ j : Fin (h+1), monomial (binaryCoeffExponent h j) (q.val.coeff (binaryCoeffExponent h j)) := by
  classical
  ext m
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m 0 + m 1 = h
  · let j : Fin (h+1) := ⟨m 0, by omega⟩
    have hj : binaryCoeffExponent h j = m := by
      apply Finsupp.ext
      intro i
      fin_cases i
      · exact binaryCoeffExponent_zero h j
      · change binaryCoeffExponent h j 1 = m 1
        rw [binaryCoeffExponent_one]
        change h - m 0 = m 1
        omega
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [MvPolynomial.coeff_monomial,ite_eq_left hj,hj]
    · intro k _ hk
      rw [MvPolynomial.coeff_monomial,ite_eq_right]
      exact fun e => hk (binaryCoeffExponent_injective h (e.trans hj.symm))
  · have hz : q.val.coeff m = 0 := by
      by_contra hn
      have hq : q.val.IsHomogeneous h := q.property
      apply hm
      simpa [Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_two] using hq hn
    rw [hz]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro j _
    rw [MvPolynomial.coeff_monomial,ite_eq_right]
    intro e
    apply hm
    exact (congrArg (fun d : Fin 2 →₀ ℕ => d 0 + d 1) e).symm.trans (binaryCoeffExponent_sum h j)

theorem binaryMonomialArray_coeff (h : ℕ) (c : Fin (h+1) → L) (i : Fin (h+1)) :
    (∑ j : Fin (h+1), monomial (binaryCoeffExponent h j) (c j)).coeff (binaryCoeffExponent h i) = c i := by
  classical
  rw [MvPolynomial.coeff_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [MvPolynomial.coeff_monomial,ite_eq_left (rfl : binaryCoeffExponent h i = binaryCoeffExponent h i)]
  · intro j _ hj
    rw [MvPolynomial.coeff_monomial,ite_eq_right]
    exact fun e => hj (binaryCoeffExponent_injective h e)

theorem binary_monomial_eq_two_powers (h : ℕ) (j : Fin (h+1)) (c : L) :
    monomial (binaryCoeffExponent h j) c =
      C c * X (0 : Fin 2)^j.val * X (1 : Fin 2)^(h-j.val) := by
  rw [MvPolynomial.monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_two,
    binaryCoeffExponent_zero,binaryCoeffExponent_one,mul_assoc]

end EPI.CobleOppositeRuling
