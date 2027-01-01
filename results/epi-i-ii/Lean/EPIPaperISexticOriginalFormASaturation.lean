import EPIPaperISexticOriginalEndpointCoefficientBounds
import EPIPaperISexticOriginalVeroneseGradedKernel
import Mathlib.Algebra.MvPolynomial.Division

/-! The literal original selected sextic at the two ends of the
Y₀ chart. A divides the actual homogeneous substitution exactly
when the original plane form is in (Y₀, implicit sextic equation).
Consequently removing one A factor descends the original degree
by one, on the actual homogeneous normalization section map.
This is a symbolic saturation, not a finite certificate. -/
noncomputable section
namespace EPIPaperISexticProj
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

private theorem parameterA_left :
    literalEndpointParameter K 0 (formA K) = Polynomial.X ^ 2 := by
  have hx : literalEndpointParameter K 0 (coordX K) = Polynomial.X := by
    rw [literalEndpointParameter,coordX,MvPolynomial.eval₂Hom_X',ite_eq_left rfl]
  have hz : literalEndpointParameter K 0 (coordZ K) = 1 := by
    rw [literalEndpointParameter,coordZ,MvPolynomial.eval₂Hom_X',
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  rw [formA,map_mul,map_pow,map_pow,hx,hz,one_pow,mul_one]

private theorem parameterA_right :
    literalEndpointParameter K 1 (formA K) = Polynomial.X ^ 4 := by
  have hx : literalEndpointParameter K 1 (coordX K) = 1 := by
    rw [literalEndpointParameter,coordX,MvPolynomial.eval₂Hom_X',
      ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]
  have hz : literalEndpointParameter K 1 (coordZ K) = Polynomial.X := by
    rw [literalEndpointParameter,coordZ,MvPolynomial.eval₂Hom_X',ite_eq_left rfl]
  rw [formA,map_mul,map_pow,map_pow,hx,hz,one_pow,one_mul]

private theorem endpointLeft_dvd_of_formA_dvd (p : SexticPlanePoly K)
    (hp : formA K ∣ literalSexticSubstitution K p) :
    Polynomial.X ^ 2 ∣ MvPolynomial.eval₂Hom Polynomial.C (literalEndpointLeftCoords K) p := by
  obtain ⟨q,hq⟩ := hp
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change ((literalEndpointTruncate K 2).comp
    (MvPolynomial.eval₂Hom Polynomial.C (literalEndpointLeftCoords K))) p = 0
  rw [← literalSextic_endpointLeft_substitution K]
  simp only [RingHom.comp_apply,hq,map_mul,parameterA_left K]
  have hzero : literalEndpointTruncate K 2 (Polynomial.X ^ 2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [hzero,zero_mul]

private theorem endpointRight_dvd_of_formA_dvd (p : SexticPlanePoly K)
    (hp : formA K ∣ literalSexticSubstitution K p) :
    Polynomial.X ^ 4 ∣ MvPolynomial.eval₂Hom Polynomial.C (literalEndpointRightCoords K) p := by
  obtain ⟨q,hq⟩ := hp
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change ((literalEndpointTruncate K 4).comp
    (MvPolynomial.eval₂Hom Polynomial.C (literalEndpointRightCoords K))) p = 0
  rw [← literalSextic_endpointRight_substitution K]
  simp only [RingHom.comp_apply,hq,map_mul,parameterA_right K]
  have hzero : literalEndpointTruncate K 4 (Polynomial.X ^ 4) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [hzero,zero_mul]

theorem literalSextic_endpoint_support_bounds_of_formA_dvd [CharZero K]
    (p : SexticPlanePoly K) {d : ℕ} (h : MvPolynomial.IsHomogeneous p d)
    (hp : formA K ∣ literalSexticSubstitution K p)
    (m : Fin 3 →₀ ℕ) (hm : m ∈ p.support) (hm0 : m 0 = 0) :
    2 ≤ m 1 ∧ 4 ≤ m 2 := by
  have hn := MvPolynomial.mem_support_iff.mp hm
  constructor
  · apply Nat.le_of_not_gt
    intro hb
    have hl := Polynomial.X_pow_dvd_iff.mp (endpointLeft_dvd_of_formA_dvd K p hp) _ hb
    rw [literalSextic_endpointLeft_coeff K p h m hm hm0] at hl
    exact hn hl
  · apply Nat.le_of_not_gt
    intro hb
    have hr := Polynomial.X_pow_dvd_iff.mp (endpointRight_dvd_of_formA_dvd K p hp) _ hb
    rw [literalSextic_endpointRight_coeff K p h m hm hm0] at hr
    exact hn ((mul_eq_zero.mp hr).resolve_right (pow_ne_zero _ (by norm_num)))

private theorem endpoint_product_mem_plane_ideal :
    (planeY K 1)^2 * (planeY K 2)^4 ∈
      Ideal.span ({planeY K 0,literalSexticImplicitEquation K} : Set (SexticPlanePoly K)) := by
  let y := planeY K 0
  let b := planeY K 1
  let c := planeY K 2
  apply Ideal.mem_span_pair.mpr
  refine ⟨62742241*b^5+c^5-64825464*y*b^3*c+
    2083136*y^2*b*c^2+5277319168*y^5,1,?_⟩
  change (62742241*b^5+c^5-64825464*y*b^3*c+
    2083136*y^2*b*c^2+5277319168*y^5)*y+1*
      (b^2*c^4-62742241*y*b^5-y*c^5+64825464*y^2*b^3*c-
        2083136*y^3*b*c^2-5277319168*y^6) = b^2*c^4
  ring

theorem literalSextic_original_formA_dvd_plane_ideal [CharZero K]
    (p : SexticPlanePoly K) {d : ℕ} (h : MvPolynomial.IsHomogeneous p d)
    (hp : formA K ∣ literalSexticSubstitution K p) :
    p ∈ Ideal.span ({planeY K 0,literalSexticImplicitEquation K} : Set (SexticPlanePoly K)) := by
  let I : Ideal (SexticPlanePoly K) :=
    Ideal.span ({planeY K 0,literalSexticImplicitEquation K} : Set (SexticPlanePoly K))
  have hy : planeY K 0 ∈ I := Ideal.subset_span (by simp)
  have hbc : (planeY K 1)^2 * (planeY K 2)^4 ∈ I := endpoint_product_mem_plane_ideal K
  change p ∈ I
  rw [p.as_sum]
  apply Ideal.sum_mem
  intro m hm
  by_cases hm0 : m 0 = 0
  · obtain ⟨h1,h2⟩ := literalSextic_endpoint_support_bounds_of_formA_dvd K p h hp m hm hm0
    have hle : Finsupp.single (1 : Fin 3) 2 + Finsupp.single (2 : Fin 3) 4 ≤ m := by
      intro j
      rcases ((show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) j) with rfl | rfl | rfl
      · rw [Finsupp.add_apply,Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),zero_add]
        exact Nat.zero_le _
      · rw [Finsupp.add_apply,Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),add_zero]
        exact h1
      · rw [Finsupp.add_apply,Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
          Finsupp.single_eq_same,zero_add]
        exact h2
    have hd : (planeY K 1)^2 * (planeY K 2)^4 ∣ MvPolynomial.monomial m (p.coeff m) := by
      change (MvPolynomial.X (1 : Fin 3) : SexticPlanePoly K)^2 *
        (MvPolynomial.X (2 : Fin 3) : SexticPlanePoly K)^4 ∣ _
      simp only [MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul_monomial,one_mul]
      exact MvPolynomial.monomial_dvd_monomial.mpr ⟨Or.inr hle,one_dvd _⟩
    obtain ⟨q,hq⟩ := hd
    rw [hq]
    exact Ideal.mul_mem_right q I hbc
  · have hd : planeY K 0 ∣ MvPolynomial.monomial m (p.coeff m) :=
      MvPolynomial.X_dvd_monomial.mpr (Or.inr hm0)
    obtain ⟨q,hq⟩ := hd
    rw [hq]
    exact Ideal.mul_mem_right q I hy

/-- Exact removal of one original Y₀ factor, preserving the genuine binary
homogeneous section. No additional degree or pair-rank hypothesis. -/
theorem literalSextic_original_formA_cancel_homogeneous [CharZero K]
    (n : ℕ) (G : ↥(grade K (6*n))) (p : ↥(planeGrade K (n+1)))
    (h : literalSexticSubstitution K p.val = formA K * G.val) :
    ∃ p₀ : ↥(planeGrade K n), literalSexticSubstitutionOnGrade K n p₀ = G := by
  have hp := literalSextic_original_formA_dvd_plane_ideal K p.val
    (show MvPolynomial.IsHomogeneous p.val (n+1) from p.property) ⟨G.val,h⟩
  obtain ⟨u,v,huv⟩ := Ideal.mem_span_pair.mp hp
  have hsub : literalSexticSubstitution K p.val =
      literalSexticSubstitution K u * formA K := by
    rw [← huv,map_add,map_mul,map_mul,literalSexticSubstitution_Y K 0,forms_0,
      literalSexticImplicitEquation_substitution K,mul_zero,add_zero]
  have hA : formA K ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (MvPolynomial.X_ne_zero (R := K) (0 : Fin 2)))
    (pow_ne_zero _ (MvPolynomial.X_ne_zero (R := K) (1 : Fin 2)))
  have hU : literalSexticSubstitution K u = G.val :=
    mul_right_cancel₀ hA (hsub.symm.trans (h.trans (mul_comm _ _)))
  refine ⟨DirectSum.decompose (planeGrade K) u n,Subtype.ext ?_⟩
  change literalSexticSubstitution K (DirectSum.decompose (planeGrade K) u n) = G.val
  rw [← literalSexticSubstitution_component K n u,hU,
    DirectSum.decompose_of_mem_same (grade K) G.property]

end EPIPaperISexticProj
