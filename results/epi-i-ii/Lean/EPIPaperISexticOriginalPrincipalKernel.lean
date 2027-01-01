import EPIPaperISexticOriginalEndpointCoefficientBounds
import EPIPaperISexticOriginalLineProjection
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Finsupp.Order

/-! Principal homogeneous kernel of the actual original sextic, by
decreasing degree after restriction to the actual line Y₀=0. -/
noncomputable section

namespace EPIPaperISexticProj
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

private abbrev boundaryExponent : Fin 3 →₀ ℕ :=
  Finsupp.single 1 2 + Finsupp.single 2 4

private theorem boundaryMonomial_eq :
    literalSexticBoundaryMonomial K = MvPolynomial.monomial boundaryExponent (1 : K) := by
  simp only [literalSexticBoundaryMonomial, planeY, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, boundaryExponent]

private theorem boundaryExponent_le {m : Fin 3 →₀ ℕ} (h₁ : 2 ≤ m 1) (h₂ : 4 ≤ m 2) :
    boundaryExponent ≤ m := by
  apply Finsupp.le_def.mpr
  intro i
  rcases ((show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i) with rfl | rfl | rfl
  · simpa only [boundaryExponent, Finsupp.add_apply, Finsupp.single_apply,
      ite_eq_right (show (1 : Fin 3) ≠ 0 by decide),
      ite_eq_right (show (2 : Fin 3) ≠ 0 by decide), zero_add] using (Nat.zero_le (m 0))
  · simpa only [boundaryExponent, Finsupp.add_apply, Finsupp.single_apply,
      ite_true,
      ite_eq_right (show (2 : Fin 3) ≠ 1 by decide), add_zero] using h₁
  · simpa only [boundaryExponent, Finsupp.add_apply, Finsupp.single_apply,
      ite_eq_right (show (1 : Fin 3) ≠ 2 by decide),
      ite_true, zero_add] using h₂

private theorem boundaryMonomial_dvd_monomial (m : Fin 3 →₀ ℕ) (a : K)
    (h : boundaryExponent ≤ m) :
    literalSexticBoundaryMonomial K ∣ MvPolynomial.monomial m a := by
  refine ⟨MvPolynomial.monomial (m-boundaryExponent) a, ?_⟩
  rw [boundaryMonomial_eq, MvPolynomial.monomial_mul_monomial, one_mul]
  exact congrArg (fun e : Fin 3 →₀ ℕ => MvPolynomial.monomial e a)
    (add_tsub_cancel_of_le h).symm

theorem literalSexticBoundary_dvd_projection [CharZero K] (q : SexticPlanePoly K) {d : ℕ}
    (hq : MvPolynomial.IsHomogeneous q d) (hqJ : q ∈ literalSexticProjectiveIdeal K) :
    literalSexticBoundaryMonomial K ∣ literalSexticLineProjection K q := by
  classical
  let I : Ideal (SexticPlanePoly K) := Ideal.span {literalSexticBoundaryMonomial K}
  have hsum : literalSexticLineProjection K q =
      ∑ m ∈ q.support, literalSexticLineProjection K (MvPolynomial.monomial m (q.coeff m)) := by
    have h := congrArg (literalSexticLineProjection K) q.as_sum
    simpa only [map_sum] using h
  apply Ideal.mem_span_singleton.mp
  change literalSexticLineProjection K q ∈ I
  rw [hsum]
  apply Submodule.sum_mem
  intro m hm
  rw [literalSexticLineProjection_monomial]
  by_cases hm0 : m 0 = 0
  · rw [ite_eq_left hm0]
    obtain ⟨h₁, h₂⟩ := literalSextic_endpoint_support_bounds K q hq hqJ m hm hm0
    exact Ideal.mem_span_singleton.mpr
      (boundaryMonomial_dvd_monomial K m (q.coeff m) (boundaryExponent_le h₁ h₂))
  · rw [ite_eq_right hm0]
    exact I.zero_mem

private theorem boundary_degree : (literalSexticBoundaryMonomial K).totalDegree = 6 := by
  have h₁ : MvPolynomial.IsHomogeneous (planeY K 1) 1 := planeY_grade K 1
  have h₂ : MvPolynomial.IsHomogeneous (planeY K 2) 1 := planeY_grade K 2
  have h : MvPolynomial.IsHomogeneous (literalSexticBoundaryMonomial K) 6 :=
    (h₁.pow 2).mul (h₂.pow 4)
  apply h.totalDegree
  rw [boundaryMonomial_eq, ne_eq, MvPolynomial.monomial_eq_zero]
  exact one_ne_zero

private theorem boundary_ne_zero : literalSexticBoundaryMonomial K ≠ 0 := by
  rw [boundaryMonomial_eq, ne_eq, MvPolynomial.monomial_eq_zero]
  exact one_ne_zero

private theorem Y0_ne_zero : planeY K 0 ≠ 0 :=
  MvPolynomial.X_ne_zero (R := K) (0 : Fin 3)

private theorem Y0_not_mem : planeY K 0 ∉ literalSexticProjectiveIdeal K := by
  intro h
  exact literalSexticY0Bar_ne_zero K (Ideal.Quotient.eq_zero_iff_mem.mpr h)

private theorem F_mul_degree_le {a s : SexticPlanePoly K} {d : ℕ}
    (ha : a.totalDegree ≤ d) (hs : a = literalSexticBoundaryMonomial K * s) :
    (literalSexticImplicitEquation K * s).totalDegree ≤ d := by
  by_cases hz : s = 0
  · simp [hz]
  · rw [MvPolynomial.totalDegree_mul_of_isDomain (literalSexticImplicitEquation_ne_zero K) hz,
      literalSexticImplicitEquation_totalDegree]
    rwa [hs, MvPolynomial.totalDegree_mul_of_isDomain (boundary_ne_zero K) hz, boundary_degree] at ha

private theorem homogeneous_degree_step [CharZero K] (q : SexticPlanePoly K) {d : ℕ}
    (hq : MvPolynomial.IsHomogeneous q d) (hqJ : q ∈ literalSexticProjectiveIdeal K) :
    ∃ r s : SexticPlanePoly K,
      q = planeY K 0 * r + literalSexticImplicitEquation K * s ∧
      r ∈ literalSexticProjectiveIdeal K ∧ (r = 0 ∨ r.totalDegree < d) := by
  let E := literalSexticLineProjection K
  let F := literalSexticImplicitEquation K
  let B := literalSexticBoundaryMonomial K
  let J := literalSexticProjectiveIdeal K
  obtain ⟨s, hs⟩ := literalSexticBoundary_dvd_projection K q hq hqJ
  have hEF : E F = B := literalSexticLineProjection_F K
  have hEE : E (E q) = E q := by
    exact congrArg (fun f : SexticPlanePoly K →+* SexticPlanePoly K => f q)
      (literalSexticLineProjection_idempotent K)
  have hEs : E (F*s) = E q := by
    have he := congrArg E hs
    change (E (E q)) = E (B*s) at he
    have hEB : E B = B := by
      rw [← hEF]
      exact congrArg (fun f : SexticPlanePoly K →+* SexticPlanePoly K => f F)
        (literalSexticLineProjection_idempotent K)
    rw [hEE, map_mul, hEB] at he
    rw [map_mul, hEF, ← he]
  have h0 : E (q-F*s) = 0 := by rw [map_sub, hEs, sub_self]
  obtain ⟨r, hr⟩ := literalSexticLineProjection_zero_dvd K (q-F*s) h0
  have hFs : F*s ∈ J := by
    rw [mul_comm]
    exact J.mul_mem_left _ (literalSexticImplicitEquation_mem K)
  have hYr : planeY K 0 * r ∈ J := by
    rw [← hr]
    exact J.sub_mem hqJ hFs
  have hrJ : r ∈ J :=
    ((literalSexticProjectiveIdeal_prime K).mem_or_mem hYr).resolve_left (Y0_not_mem K)
  refine ⟨r, s, sub_eq_iff_eq_add.mp hr, hrJ, ?_⟩
  by_cases hr0 : r = 0
  · exact Or.inl hr0
  · right
    have hdeg : (E q).totalDegree ≤ d :=
      (literalSexticLineProjection_homogeneous K q hq).totalDegree_le
    have hdegFs : (F*s).totalDegree ≤ d := F_mul_degree_le K hdeg hs
    have hneg : (-(F*s)).totalDegree = (F*s).totalDegree := by
      simp only [MvPolynomial.totalDegree, MvPolynomial.support_neg]
    have hmax : (q-F*s).totalDegree ≤ d := by
      rw [sub_eq_add_neg]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le hq.totalDegree_le (hneg.trans_le hdegFs))
    have hrdeg : (q-F*s).totalDegree = 1 + r.totalDegree := by
      rw [hr, MvPolynomial.totalDegree_mul_of_isDomain (Y0_ne_zero K) hr0]
      rw [show (planeY K 0).totalDegree = 1 from MvPolynomial.totalDegree_X _]
    omega

theorem literalSexticOriginalProjectiveIdeal_eq_span_implicitEquation [CharZero K] :
    literalSexticProjectiveIdeal K = Ideal.span {literalSexticImplicitEquation K} := by
  classical
  let J := literalSexticProjectiveIdeal K
  let I : Ideal (SexticPlanePoly K) := Ideal.span {literalSexticImplicitEquation K}
  have h (n : ℕ) : ∀ p : SexticPlanePoly K, p.totalDegree = n → p ∈ J → p ∈ I := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p hpdeg hpJ
      have he : (∑ i ∈ Finset.range (p.totalDegree+1),
          MvPolynomial.homogeneousComponent i p) = p :=
        MvPolynomial.sum_homogeneousComponent p
      rw [← he]
      apply Submodule.sum_mem
      intro i hi
      let q := MvPolynomial.homogeneousComponent i p
      have hqH : MvPolynomial.IsHomogeneous q i :=
        MvPolynomial.homogeneousComponent_isHomogeneous _ _
      have hqJ : q ∈ J := MvPolynomial.homogeneousComponent_mem_of_mem
        (literalSexticProjectiveIdeal_homogeneous K) hpJ i
      have hin : i ≤ n := by
        have hh := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        exact hpdeg ▸ hh
      obtain ⟨r, s, hq, hrJ, hr⟩ := homogeneous_degree_step K q hqH hqJ
      change q ∈ I
      rw [hq]
      apply I.add_mem
      · apply I.mul_mem_left
        rcases hr with rfl | hr
        · exact I.zero_mem
        · exact ih _ (hr.trans_le hin) r rfl hrJ
      · rw [mul_comm]
        exact I.mul_mem_left _ (Ideal.mem_span_singleton_self _)
  apply le_antisymm
  · exact fun p hp => h p.totalDegree p rfl hp
  · exact Ideal.span_le.mpr (by
      intro p hp
      obtain rfl := Set.mem_singleton_iff.mp hp
      exact literalSexticImplicitEquation_mem K)

end EPIPaperISexticProj
