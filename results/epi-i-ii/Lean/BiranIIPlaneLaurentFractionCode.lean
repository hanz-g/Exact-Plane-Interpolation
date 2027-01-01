import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Group.Finsupp

/-! Literal chart fractions with monomial denominators have finite homogeneous
Laurent coefficient support. The comparison below is compatible with exactly
the cross multiplication used by the original Proj twisting sheaf fractions. -/
namespace BiranII.PlaneLaurentFractionCode
open MvPolynomial
set_option autoImplicit false
noncomputable section
universe u

/-- Numerator exponent minus the literal denominator exponent. -/
def planeFractionExponent (m : Fin 3 →₀ ℕ) :
    (Fin 3 →₀ ℕ) ↪ (Fin 3 → ℤ) where
  toFun e i := (e i : ℤ) - (m i : ℤ)
  inj' := by
    intro e d h
    apply Finsupp.ext
    intro i
    have hi := congrFun h i
    change (e i : ℤ) - (m i : ℤ) = (d i : ℤ) - (m i : ℤ) at hi
    omega

variable {k : Type u} [CommRing k]

def planeFractionLaurent (m : Fin 3 →₀ ℕ) (F : MvPolynomial (Fin 3) k) :
    (Fin 3 → ℤ) →₀ k :=
  Finsupp.embDomain (planeFractionExponent m) (AddMonoidAlgebra.coeff F)

theorem plane_fraction_laurent_injective (m : Fin 3 →₀ ℕ) :
    Function.Injective (planeFractionLaurent (k := k) m) :=
  fun _ _ h => AddMonoidAlgebra.coeff_injective
    (Finsupp.embDomain_injective (planeFractionExponent m) h)

theorem plane_fraction_laurent_add (m : Fin 3 →₀ ℕ) (F G : MvPolynomial (Fin 3) k) :
    planeFractionLaurent m (F + G) = planeFractionLaurent m F + planeFractionLaurent m G :=
  Finsupp.embDomain_add (planeFractionExponent m) (AddMonoidAlgebra.coeff F) (AddMonoidAlgebra.coeff G)

theorem plane_fraction_laurent_neg_outside_denominator
    (m : Fin 3 →₀ ℕ) (F : MvPolynomial (Fin 3) k) (i : Fin 3)
    (hm : m i = 0) (e : Fin 3 → ℤ) (he : e i < 0) :
    planeFractionLaurent m F e = 0 := by
  refine Finsupp.embDomain_of_notMem_range _ _ _ ?_
  rintro ⟨d,hd⟩
  have h := congrFun hd i
  change (d i : ℤ) - (m i : ℤ) = e i at h
  omega

theorem plane_fraction_laurent_raise_both
    (m n : Fin 3 →₀ ℕ) (F : MvPolynomial (Fin 3) k) :
    planeFractionLaurent (m+n) (monomial n (1 : k) * F) = planeFractionLaurent m F := by
  induction F using MvPolynomial.induction_on' with
  | monomial p a =>
    rw [monomial_mul_monomial,one_mul]
    change Finsupp.embDomain (planeFractionExponent (m+n)) (Finsupp.single (n+p) a) =
      Finsupp.embDomain (planeFractionExponent m) (Finsupp.single p a)
    rw [Finsupp.embDomain_single,Finsupp.embDomain_single]
    congr 1
    funext i
    change ((n + p) i : ℤ) - ((m + n) i : ℤ) = (p i : ℤ) - (m i : ℤ)
    simp only [Finsupp.add_apply, Int.natCast_add]
    omega
  | add F G hF hG =>
    rw [mul_add, plane_fraction_laurent_add, plane_fraction_laurent_add, hF,hG]

theorem plane_laurent_fraction_eq_iff_coeff_cross
    (m n : Fin 3 →₀ ℕ) (F G : MvPolynomial (Fin 3) k) :
    planeFractionLaurent m F = planeFractionLaurent n G ↔
      monomial n (1 : k) * F = monomial m (1 : k) * G := by
  have hF := plane_fraction_laurent_raise_both m n F
  have hG := plane_fraction_laurent_raise_both n m G
  rw [add_comm n m] at hG
  rw [← hF, ← hG]
  exact (plane_fraction_laurent_injective (k := k) (m+n)).eq_iff

end
end BiranII.PlaneLaurentFractionCode
