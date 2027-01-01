import EPIPaperISexticOriginalEndpointSubstitution
import EPIPaperISexticActualChart
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The exact original [X:1] affine parameter read preserves all
homogeneous binary coefficients. This is what lets a nonzero original
cubic pullback count its eighteen actual contacts with multiplicity. -/
noncomputable section
namespace EPIPaperISexticProj
open Polynomial
universe u
variable (K : Type u) [Field K]

private theorem originalZDehom_monomial (e : Fin 2 →₀ ℕ) (c : K) :
    literalEndpointParameter K 0 (MvPolynomial.monomial e c) =
      Polynomial.monomial (e 0) c := by
  rw [literalEndpointParameter, MvPolynomial.eval₂Hom_monomial,
    Finsupp.prod_fintype e _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp only [ite_true, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
    one_pow, mul_one, Polynomial.C_mul_X_pow_eq_monomial]

private theorem originalZDehom_sum (p : Poly K) :
    literalEndpointParameter K 0 p =
      ∑ e ∈ p.support, Polynomial.monomial (e 0) (p.coeff e) := by
  conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
  exact Finset.sum_congr rfl fun e _ => originalZDehom_monomial K e (p.coeff e)

private theorem originalBinarySupport_degree (p : Poly K) {n : ℕ}
    (hp : MvPolynomial.IsHomogeneous p n) {e : Fin 2 →₀ ℕ} (he : e ∈ p.support) :
    n = e 0 + e 1 := by
  refine (hp.degree_eq_sum_deg_support he).trans ?_
  change e.sum (fun _ v => v) = _
  rw [Finsupp.sum_fintype e _ (fun _ => rfl), Fin.sum_univ_two]

theorem originalZDehom_coeff_of_mem_support (p : Poly K) {n : ℕ}
    (hp : MvPolynomial.IsHomogeneous p n) {e : Fin 2 →₀ ℕ} (he : e ∈ p.support) :
    (literalEndpointParameter K 0 p).coeff (e 0) = p.coeff e := by
  classical
  have h : (literalEndpointParameter K 0 p).coeff (e 0) =
      ∑ d ∈ p.support, (Polynomial.monomial (d 0) (p.coeff d)).coeff (e 0) := by
    rw [originalZDehom_sum]
    exact map_sum (Polynomial.lcoeff K (e 0)) _ _
  rw [h, Finset.sum_eq_single_of_mem e he]
  · simp
  · intro d hd hne
    have h₀ : d 0 ≠ e 0 := by
      intro hzero
      have hde := originalBinarySupport_degree K p hp hd
      have hee := originalBinarySupport_degree K p hp he
      have hone : d 1 = e 1 := by omega
      apply hne
      ext i
      fin_cases i
      · exact hzero
      · exact hone
    simp [Polynomial.coeff_monomial, Ne.symm h₀]

theorem originalZDehom_natDegree_le (p : Poly K) {n : ℕ}
    (hp : MvPolynomial.IsHomogeneous p n) :
    (literalEndpointParameter K 0 p).natDegree ≤ n := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro d hd
  rw [originalZDehom_sum]
  change (Polynomial.lcoeff K d) (∑ e ∈ p.support,
    Polynomial.monomial (e 0) (p.coeff e)) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro e he
  have hh := originalBinarySupport_degree K p hp he
  have hn : e 0 ≠ d := by omega
  change (Polynomial.monomial (e 0) (p.coeff e)).coeff d = 0
  simp [Polynomial.coeff_monomial, Ne.symm hn]

theorem originalZDehom_eq_zero_of_homogeneous (p : Poly K) {n : ℕ}
    (hp : MvPolynomial.IsHomogeneous p n) (hz : literalEndpointParameter K 0 p = 0) :
    p = 0 := by
  ext e
  by_cases he : e ∈ p.support
  · have h := originalZDehom_coeff_of_mem_support K p hp he
    rw [hz, Polynomial.coeff_zero] at h
    simpa using h.symm
  · have h : p.coeff e = 0 := by
      by_contra hn
      exact he (MvPolynomial.mem_support_iff.mpr hn)
    simpa using h

/-- The affine polynomial comes from the original normalized source
parameter, not from an independently renormalized line. -/
theorem originalZDehom_eval (p : Poly K) (a : K) :
    (literalEndpointParameter K 0 p).eval a = paramPolynomial (RingHom.id K) a p := by
  have h : (Polynomial.evalRingHom a).comp (literalEndpointParameter K 0) =
      paramPolynomial (RingHom.id K) a := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, literalEndpointParameter, paramPolynomial,
        MvPolynomial.eval₂Hom_C, Polynomial.coe_evalRingHom, Polynomial.eval_C, RingHom.id_apply]
    · intro i
      fin_cases i
      · simp [literalEndpointParameter, paramPolynomial, paramCoords, MvPolynomial.eval₂Hom_X']
      · simp [literalEndpointParameter, paramPolynomial, paramCoords, MvPolynomial.eval₂Hom_X']
  exact RingHom.congr_fun h p

end EPIPaperISexticProj
