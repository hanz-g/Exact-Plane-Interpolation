import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Eval

/-! Coefficient normalization for actual nonzero plane polynomial factors.
The distinguished monomial depends only on the finite support, hence
is unchanged by field automorphisms and by multiplication by any
nonzero constant. This gives literal, not merely associated, conjugates. -/
namespace EPI.NativeGenericMovingMember
open MvPolynomial
set_option autoImplicit false
noncomputable section
universe u
variable {E : Type u} [Field E] {n : ℕ}

def supportAnchor (s : Finset (Fin n →₀ ℕ)) : Fin n →₀ ℕ :=
  if h : s.Nonempty then Classical.choose h else 0

private theorem supportAnchor_mem (s : Finset (Fin n →₀ ℕ)) (h : s.Nonempty) :
    supportAnchor s ∈ s := by
  rw [supportAnchor,dite_eq_left h]
  exact Classical.choose_spec h

theorem supportAnchor_coeff_ne_zero (p : MvPolynomial (Fin n) E) (hp : p ≠ 0) :
    p.coeff (supportAnchor p.support) ≠ 0 :=
  mem_support_iff.mp (supportAnchor_mem p.support (support_nonempty.mpr hp))

def coefficientNormalize (p : MvPolynomial (Fin n) E) : MvPolynomial (Fin n) E :=
  C ((p.coeff (supportAnchor p.support))⁻¹) * p

theorem associated_coefficientNormalize (p : MvPolynomial (Fin n) E) (hp : p ≠ 0) :
    Associated p (coefficientNormalize p) := by
  have hCoeff := supportAnchor_coeff_ne_zero p hp
  have hu : IsUnit (C ((p.coeff (supportAnchor p.support))⁻¹) : MvPolynomial (Fin n) E) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero hCoeff)).map C
  refine ⟨hu.unit,?_⟩
  change p * (hu.unit : MvPolynomial (Fin n) E) = coefficientNormalize p
  rw [hu.unit_spec,coefficientNormalize,mul_comm p]

/-- Changing a factor by a nonzero constant changes neither support
nor its normalized polynomial. -/
theorem coefficientNormalize_C_mul (p : MvPolynomial (Fin n) E) (a : E) (ha : a ≠ 0) :
    coefficientNormalize (C a * p) = coefficientNormalize p := by
  have hs : (C a*p).support = p.support := by
    rw [← smul_eq_C_mul]
    exact support_smul_eq ha p
  unfold coefficientNormalize
  rw [hs,coeff_C_mul,← mul_assoc,← map_mul,mul_inv_rev,inv_mul_cancel_right₀ ha]

theorem coefficientNormalize_eq_of_associated (p q : MvPolynomial (Fin n) E)
    (h : Associated p q) : coefficientNormalize p = coefficientNormalize q := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨r,hr,hEq⟩ := isUnit_iff_eq_C_of_isReduced.mp (a.isUnit : IsUnit (a : MvPolynomial (Fin n) E))
  have hq : q = C r * p := ha.symm.trans (by rw [hEq,mul_comm])
  rw [hq,coefficientNormalize_C_mul p r hr.ne_zero]

theorem coefficientNormalize_idempotent (p : MvPolynomial (Fin n) E) (hp : p ≠ 0) :
    coefficientNormalize (coefficientNormalize p) = coefficientNormalize p :=
  coefficientNormalize_C_mul p _ (inv_ne_zero (supportAnchor_coeff_ne_zero p hp))

/-- The literal coefficient normalization commutes with the action of
any field automorphism. -/
theorem coefficientNormalize_map (g : E ≃+* E) (p : MvPolynomial (Fin n) E) :
    coefficientNormalize (MvPolynomial.map g.toRingHom p) =
      MvPolynomial.map g.toRingHom (coefficientNormalize p) := by
  have hs : (MvPolynomial.map g.toRingHom p).support = p.support :=
    support_map_of_injective p g.injective
  unfold coefficientNormalize
  rw [hs,coeff_map,map_mul,map_C]
  let a : E := p.coeff (supportAnchor p.support)
  have hi : g.toRingHom (a⁻¹) = (g.toRingHom a)⁻¹ := map_inv₀ g.toRingHom a
  exact congrArg (fun z : E => C z * MvPolynomial.map g.toRingHom p) hi.symm

/-- Two already normalized actual factors that are associated are
literally equal. This prevents duplicates in the finite Galois orbit. -/
theorem eq_of_normalized_associated (p q : MvPolynomial (Fin n) E)
    (hp : coefficientNormalize p = p) (hq : coefficientNormalize q = q)
    (h : Associated p q) : p = q :=
  hp.symm.trans ((coefficientNormalize_eq_of_associated p q h).trans hq)

end
end EPI.NativeGenericMovingMember
