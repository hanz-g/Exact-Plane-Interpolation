import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Coeff
import EPIPaperIActualPlaneChartOneGradedSwap

/-! Canonical homogenization at the actual total degree, and its nonzero
leading restriction on the original X₁ chart modulo X₀/X₁. -/

open scoped BigOperators

namespace EPIPaperI.ActualPlaneInfinityLead

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartOne

noncomputable section
universe u
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

def exponentDegree (s : Fin 2 →₀ ℕ) : ℕ := s 0 + s 1

private theorem sum_exponents (s : Fin 2 →₀ ℕ) :
    (s.sum fun _ e => e) = exponentDegree s := by
  change (s.sum fun _ e => e) = s 0 + s 1
  rw [Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two]

private theorem exponentDegree_le (P : Poly₂ K) {s : Fin 2 →₀ ℕ} (hs : s ∈ P.support) :
    exponentDegree s ≤ P.totalDegree := by
  simpa only [sum_exponents] using MvPolynomial.le_totalDegree hs

def homTerm (P : Poly₂ K) (s : Fin 2 →₀ ℕ) : Poly₃ K :=
  MvPolynomial.C (P.coeff s) *
    MvPolynomial.X (0 : Fin 3) ^ (P.totalDegree - exponentDegree s) *
    MvPolynomial.X (1 : Fin 3) ^ s 0 * MvPolynomial.X (2 : Fin 3) ^ s 1

/-- The homogenizer is the original X₀ and the exponent is exactly the
total degree minus the degree of the term, not an auxiliary degree. -/
def clearedHomogenization (P : Poly₂ K) : Poly₃ K :=
  ∑ s ∈ P.support, homTerm K P s

theorem clearedHomogenization_mem (P : Poly₂ K) :
    clearedHomogenization K P ∈ grade K P.totalDegree := by
  classical
  unfold clearedHomogenization
  apply sum_mem
  intro s hs
  refine (MvPolynomial.mem_homogeneousSubmodule _ _).2 ?_
  have h := ((MvPolynomial.isHomogeneous_C_mul_X_pow (P.coeff s)
    (0 : Fin 3) (P.totalDegree - exponentDegree s)).mul
      (MvPolynomial.isHomogeneous_X_pow (1 : Fin 3) (s 0))).mul
        (MvPolynomial.isHomogeneous_X_pow (2 : Fin 3) (s 1))
  have hle := exponentDegree_le K P hs
  have hdeg : P.totalDegree - exponentDegree s + s 0 + s 1 = P.totalDegree := by
    unfold exponentDegree at hle ⊢
    omega
  exact Eq.mp (congrArg (fun d => (homTerm K P s).IsHomogeneous d) hdeg) h

private theorem coordinateEvaluation_C (a : K) :
    coordinateEvaluation K (MvPolynomial.C a) = MvPolynomial.C a :=
  MvPolynomial.eval₂Hom_C _ _ a

private theorem coordinateEvaluation_X₀ :
    coordinateEvaluation K (MvPolynomial.X (0 : Fin 3)) = 1 :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem coordinateEvaluation_X₁ :
    coordinateEvaluation K (MvPolynomial.X (1 : Fin 3)) = MvPolynomial.X (0 : Fin 2) :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem coordinateEvaluation_X₂ :
    coordinateEvaluation K (MvPolynomial.X (2 : Fin 3)) = MvPolynomial.X (1 : Fin 2) :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem evaluate_zero_clearedHomogenization (P : Poly₂ K) :
    coordinateEvaluation K (clearedHomogenization K P) = P := by
  classical
  unfold clearedHomogenization
  rw [map_sum]
  refine (Finset.sum_congr rfl (fun s _ => ?_)).trans (MvPolynomial.support_sum_monomial_coeff P)
  simp only [homTerm, map_mul, map_pow, coordinateEvaluation_C, coordinateEvaluation_X₀,
    coordinateEvaluation_X₁, coordinateEvaluation_X₂, one_pow, mul_one]
  rw [MvPolynomial.monomial_eq, Finsupp.prod_pow, Fin.prod_univ_two, mul_assoc]

/-- Reduction of the actual chart-one K[u,v] along its infinity divisor u=0. -/
def reduceU : Poly₂ K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C (Fin.cases 0 (fun _ : Fin 1 => Polynomial.X))

theorem reduceU_C (a : K) : reduceU K (MvPolynomial.C a) = Polynomial.C a :=
  MvPolynomial.eval₂Hom_C _ _ a

theorem reduceU_X₀ : reduceU K (MvPolynomial.X (0 : Fin 2)) = 0 :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem reduceU_X₁ : reduceU K (MvPolynomial.X (1 : Fin 2)) = Polynomial.X :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- The leading polynomial on the infinity line in the actual X₁ chart. -/
def infinityLead (P : Poly₂ K) : Polynomial K :=
  reduceU K (evaluation₁ K (clearedHomogenization K P))

private def infinityEval : Poly₃ K →+* Polynomial K := (reduceU K).comp (evaluation₁ K)

private theorem infinityEval_C (a : K) :
    infinityEval K (MvPolynomial.C a) = Polynomial.C a := by
  change reduceU K (evaluation₁ K (MvPolynomial.C a)) = Polynomial.C a
  rw [show evaluation₁ K (MvPolynomial.C a) = MvPolynomial.C a from
    MvPolynomial.eval₂Hom_C _ _ a, reduceU_C]

private theorem infinityEval_X₀ :
    infinityEval K (MvPolynomial.X (0 : Fin 3)) = 0 := by
  change reduceU K (evaluation₁ K (MvPolynomial.X (0 : Fin 3))) = 0
  rw [show evaluation₁ K (MvPolynomial.X (0 : Fin 3)) = MvPolynomial.X (0 : Fin 2) from
    MvPolynomial.eval₂Hom_X' _ _ _, reduceU_X₀]

private theorem infinityEval_X₁ :
    infinityEval K (MvPolynomial.X (1 : Fin 3)) = 1 := by
  change reduceU K (evaluation₁ K (MvPolynomial.X (1 : Fin 3))) = 1
  rw [show evaluation₁ K (MvPolynomial.X (1 : Fin 3)) = 1 from
    MvPolynomial.eval₂Hom_X' _ _ _, map_one]

private theorem infinityEval_X₂ :
    infinityEval K (MvPolynomial.X (2 : Fin 3)) = Polynomial.X := by
  change reduceU K (evaluation₁ K (MvPolynomial.X (2 : Fin 3))) = Polynomial.X
  rw [show evaluation₁ K (MvPolynomial.X (2 : Fin 3)) = MvPolynomial.X (1 : Fin 2) from
    MvPolynomial.eval₂Hom_X' _ _ _, reduceU_X₁]

private theorem coeff_infinityEval_term (P : Poly₂ K) (s : Fin 2 →₀ ℕ)
    (hs : s ∈ P.support) (n : ℕ) :
    (infinityEval K (homTerm K P s)).coeff n =
      if exponentDegree s = P.totalDegree then
        if n = s 1 then P.coeff s else 0
      else 0 := by
  simp only [homTerm, map_mul, map_pow, infinityEval_C, infinityEval_X₀,
    infinityEval_X₁, infinityEval_X₂, one_pow, mul_one]
  by_cases h : exponentDegree s = P.totalDegree
  · simp only [h, Nat.sub_self, pow_zero, mul_one, ite_true, Polynomial.coeff_C_mul_X_pow]
  · have hle := exponentDegree_le K P hs
    have hn : P.totalDegree - exponentDegree s ≠ 0 := by omega
    rw [zero_pow hn, mul_zero, zero_mul, Polynomial.coeff_zero, ite_eq_right h]

private theorem exponent_eq_of_same_degree_second {s t : Fin 2 →₀ ℕ}
    (hd : exponentDegree s = exponentDegree t) (h₁ : s 1 = t 1) : s = t := by
  have h₀ : s 0 = t 0 := by
    unfold exponentDegree at hd
    omega
  apply Finsupp.ext
  intro i
  refine Fin.cases h₀ (fun j => ?_) i
  have hj : j = (0 : Fin 1) := Fin.eq_zero j
  subst j
  exact h₁

theorem infinityLead_coeff_at_top (P : Poly₂ K) (s : Fin 2 →₀ ℕ)
    (hs : s ∈ P.support) (hdeg : exponentDegree s = P.totalDegree) :
    (infinityLead K P).coeff (s 1) = P.coeff s := by
  classical
  change (infinityEval K (clearedHomogenization K P)).coeff (s 1) = P.coeff s
  unfold clearedHomogenization
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine (Finset.sum_eq_single_of_mem s hs (fun t ht hts => ?_)).trans ?_
  · rw [coeff_infinityEval_term K P t ht]
    by_cases htd : exponentDegree t = P.totalDegree
    · have hne : s 1 ≠ t 1 := fun he =>
        hts (exponent_eq_of_same_degree_second (htd.trans hdeg.symm) he.symm)
      rw [ite_eq_left htd, ite_eq_right hne]
    · exact ite_eq_right htd
  · rw [coeff_infinityEval_term K P s hs, ite_eq_left hdeg, ite_eq_left rfl]

/-- The mod-u polynomial is nonzero for every nonzero affine polynomial,
over the very same field; this uses coefficients, not field-valued points. -/
theorem infinityLead_ne_zero (P : Poly₂ K) (hP : P ≠ 0) : infinityLead K P ≠ 0 := by
  classical
  obtain ⟨s, hs, hsPeak⟩ := P.support.exists_mem_eq_sup
    (MvPolynomial.support_nonempty.mpr hP) (fun m : Fin 2 →₀ ℕ => m.sum fun _ e => e)
  have hsSum : (s.sum fun _ e => e) = P.totalDegree := hsPeak.symm
  have hdeg : exponentDegree s = P.totalDegree := (sum_exponents s).symm.trans hsSum
  have hc : P.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  intro hz
  have he := infinityLead_coeff_at_top K P s hs hdeg
  rw [hz, Polynomial.coeff_zero] at he
  exact hc he.symm

theorem actualChartOne_homogeneousFraction_at_infinity (P : Poly₂ K) :
    reduceU K (dehomogenize₁ K (homogeneousFraction₁ K P.totalDegree
      (clearedHomogenization K P) (clearedHomogenization_mem K P))) = infinityLead K P :=
  congrArg (reduceU K) (dehomogenize₁_homogeneousFraction₁ K P.totalDegree
    (clearedHomogenization K P) (clearedHomogenization_mem K P))

end
end EPIPaperI.ActualPlaneInfinityLead
