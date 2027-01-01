import BiranIINativeAttachingBinaryProjectiveForms
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic.FinCases

/-! The exact retained-label binary homogeneous denominator split.
For every actual monomial of degree 2*a+n at least one of its two
exponents is at least a. Divide that monomial by the corresponding
actual variable power; the two sums have degree a+n. No Laurent
model, rank computation or change of attaching labels. -/
namespace BiranII.NativeAttachingBinaryHomogeneousSplit
open MvPolynomial
open BiranII.NativeAttachingBinaryProjectiveFractions
open BiranII.NativeAttachingBinaryProjectiveForms
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u

private theorem attaching_label_univ_eq_pair :
    (Finset.univ : Finset AttachingLabels) = {firstAttachingLabel,secondAttachingLabel} := by
  ext z
  simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
  rcases z with ⟨z,hz⟩
  cases z with
  | none => exact False.elim (hz rfl)
  | some i =>
    fin_cases i
    · exact Or.inl (Subtype.ext rfl)
    · exact Or.inr (Subtype.ext rfl)

private theorem attaching_degree_eq_two (d : AttachingLabels →₀ ℕ) :
    d.degree = d firstAttachingLabel + d secondAttachingLabel := by
  rw [Finsupp.degree_eq_sum,attaching_label_univ_eq_pair,
    Finset.sum_pair (by decide : firstAttachingLabel ≠ secondAttachingLabel)]

private theorem attaching_monomial_reduced_degree
    (d : AttachingLabels →₀ ℕ) (i : AttachingLabels) (a n : ℕ)
    (hd : d.degree = 2*a+n) (hi : a ≤ d i) :
    (d - Finsupp.single i a).degree = a+n := by
  have hs : Finsupp.single i a ≤ d := Finsupp.single_le_iff.mpr hi
  have hcancel : d - Finsupp.single i a + Finsupp.single i a = d :=
    tsub_add_cancel_of_le hs
  have hsum : (d - Finsupp.single i a).degree + a = 2*a+n := by
    simpa only [map_add,Finsupp.degree_single,hd] using
      congrArg (fun e : AttachingLabels →₀ ℕ => e.degree) hcancel
  omega

private theorem attaching_monomial_mul_reduced
    (k : Type u) [Field k] (d : AttachingLabels →₀ ℕ)
    (i : AttachingLabels) (a : ℕ) (c : k) (hi : a ≤ d i) :
    (X i : MvPolynomial AttachingLabels k)^a *
      monomial (d - Finsupp.single i a) c = monomial d c := by
  have hs : Finsupp.single i a ≤ d := Finsupp.single_le_iff.mpr hi
  rw [X_pow_eq_monomial,monomial_mul_monomial,one_mul,add_tsub_cancel_of_le hs]

theorem actual_attaching_homogeneous_two_denominator_split
    (k : Type u) [Field k] (a n : ℕ)
    (F : attachingGrading k (2*a+n)) :
    ∃ p q : attachingGrading k (a+n),
      F.val = (X secondAttachingLabel : MvPolynomial AttachingLabels k)^a * p.val +
        (X firstAttachingLabel : MvPolynomial AttachingLabels k)^a * q.val := by
  classical
  have hF : F.val.IsHomogeneous (2*a+n) :=
    (mem_homogeneousSubmodule _ _).mp F.property
  have hd (d : AttachingLabels →₀ ℕ) (he : d ∈ F.val.support) :
      d.degree = 2*a+n := by
    rw [Finsupp.degree_apply]
    exact (hF.degree_eq_sum_deg_support he).symm
  have hfirst (d : AttachingLabels →₀ ℕ) (he : d ∈ F.val.support)
      (h : ¬ a ≤ d secondAttachingLabel) : a ≤ d firstAttachingLabel := by
    have h₁ := hd d he
    rw [attaching_degree_eq_two] at h₁
    omega
  let P : (AttachingLabels →₀ ℕ) → MvPolynomial AttachingLabels k := fun d =>
    if a ≤ d secondAttachingLabel then
      monomial (d - Finsupp.single secondAttachingLabel a) (F.val.coeff d)
    else 0
  let Q : (AttachingLabels →₀ ℕ) → MvPolynomial AttachingLabels k := fun d =>
    if a ≤ d secondAttachingLabel then 0
    else monomial (d - Finsupp.single firstAttachingLabel a) (F.val.coeff d)
  have hp : (∑ d ∈ F.val.support, P d) ∈ attachingGrading k (a+n) := by
    apply Submodule.sum_mem
    intro d he
    by_cases h : a ≤ d secondAttachingLabel
    · simp only [P,ite_eq_left h]
      exact (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_monomial _
        (attaching_monomial_reduced_degree d secondAttachingLabel a n (hd d he) h))
    · simp [P,h]
  have hq : (∑ d ∈ F.val.support, Q d) ∈ attachingGrading k (a+n) := by
    apply Submodule.sum_mem
    intro d he
    by_cases h : a ≤ d secondAttachingLabel
    · simp [Q,h]
    · simp only [Q,ite_eq_right h]
      exact (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_monomial _
        (attaching_monomial_reduced_degree d firstAttachingLabel a n
          (hd d he) (hfirst d he h)))
  refine ⟨⟨∑ d ∈ F.val.support, P d,hp⟩,⟨∑ d ∈ F.val.support, Q d,hq⟩,?_⟩
  calc
    F.val = ∑ d ∈ F.val.support, monomial d (F.val.coeff d) :=
      (support_sum_monomial_coeff F.val).symm
    _ = ∑ d ∈ F.val.support,
        ((X secondAttachingLabel : MvPolynomial AttachingLabels k)^a * P d +
          (X firstAttachingLabel : MvPolynomial AttachingLabels k)^a * Q d) := by
      refine Finset.sum_congr rfl ?_
      intro d he
      by_cases h : a ≤ d secondAttachingLabel
      · simp only [P,Q,ite_eq_left h,mul_zero,add_zero]
        exact (attaching_monomial_mul_reduced k d secondAttachingLabel a (F.val.coeff d) h).symm
      · simp only [P,Q,ite_eq_right h,mul_zero,zero_add]
        exact (attaching_monomial_mul_reduced k d firstAttachingLabel a (F.val.coeff d)
          (hfirst d he h)).symm
    _ = (X secondAttachingLabel : MvPolynomial AttachingLabels k)^a * (∑ d ∈ F.val.support, P d) +
        (X firstAttachingLabel : MvPolynomial AttachingLabels k)^a * (∑ d ∈ F.val.support, Q d) := by
      simp only [Finset.sum_add_distrib,Finset.mul_sum]

end
end BiranII.NativeAttachingBinaryHomogeneousSplit
