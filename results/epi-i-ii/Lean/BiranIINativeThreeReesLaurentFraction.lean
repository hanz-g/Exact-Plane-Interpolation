import BiranIIPlaneLaurentFiniteDenominator
import BiranIIPlaneLaurentHomogeneousFraction
import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.ReesAlgebra.Grading

/-! Native homogeneous fractions on the blowup of the literal polynomial
three-coordinate origin. The degree condition is a half-space, not a
single homogeneous degree. The numerator is an actual element of the
Rees grade and is constructed from the original polynomial coefficients. -/
namespace BiranII.NativeThreeReesLaurentFraction
open MvPolynomial
open BiranII.PlaneLaurentFractionCode BiranII.PlaneLaurentFiniteDenominator
open BiranII.PlaneLaurentHomogeneousFraction
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [CommRing k]

abbrev base := MvPolynomial (Fin 3) k
abbrev origin : Ideal (base k) := MvPolynomial.idealOfVars (Fin 3) k
abbrev grade := reesAlgebra.grade (origin k)

def gradeCoeff {n : ℕ} (a : grade k n) : base k :=
  (a.val.val : Polynomial (base k)).coeff n

theorem gradeCoeff_mem {n : ℕ} (a : grade k n) :
    gradeCoeff k a ∈ origin k ^ n :=
  (mem_reesAlgebra_iff (origin k) a.val.val).mp a.val.property n

def gradeOfCoeff {n : ℕ} (a : base k) (ha : a ∈ origin k ^ n) : grade k n :=
  ⟨⟨Polynomial.monomial n a, reesAlgebra.monomial_mem.mpr ha⟩,
    reesAlgebra.monomial_mem_grade ha⟩

theorem gradeCoeff_gradeOfCoeff {n : ℕ} (a : base k) (ha : a ∈ origin k ^ n) :
    gradeCoeff k (gradeOfCoeff k a ha) = a := by
  exact Polynomial.coeff_monomial_same _ _

theorem gradeCoeff_injective (n : ℕ) : Function.Injective (gradeCoeff k (n := n)) := by
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  exact ((reesAlgebra.mem_grade_iff_monomial_coeff.mp a.property).symm.trans
    ((congrArg (Polynomial.monomial n) h).trans
      (reesAlgebra.mem_grade_iff_monomial_coeff.mp b.property)))

/-- The true degree-zero Rees fraction with denominator a monomial power. -/
def fractionCode (m : Fin 3 →₀ ℕ) (N : ℕ) (a : grade k (N*m.degree)) :
    (Fin 3 → ℤ) →₀ k :=
  planeFractionLaurent (N • m) (gradeCoeff k a)

theorem actual_rees_fraction_code_support (m : Fin 3 →₀ ℕ) (N : ℕ)
    (a : grade k (N*m.degree)) :
    (∀ e ∈ (fractionCode k m N a).support, 0 ≤ planeSignedDegree e) ∧
    (∀ e ∈ (fractionCode k m N a).support, ∀ i : Fin 3, m i = 0 → 0 ≤ e i) := by
  classical
  have ha := (MvPolynomial.mem_pow_idealOfVars_iff (N*m.degree) (gradeCoeff k a)).mp
    (gradeCoeff_mem k a)
  constructor
  · intro e he
    change e ∈ (Finsupp.embDomain (planeFractionExponent (N • m))
      (AddMonoidAlgebra.coeff (gradeCoeff k a))).support at he
    rw [Finsupp.support_embDomain] at he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp he
    have hd := ha p hp
    rw [plane_fraction_exponent_has_difference_degree, plane_denominator_nsmul_degree]
    exact sub_nonneg.mpr (by exact_mod_cast hd)
  · intro e he i hi
    by_contra! h
    apply (Finsupp.mem_support_iff.mp he)
    change planeFractionLaurent (N • m) (gradeCoeff k a) e = 0
    exact plane_fraction_laurent_neg_outside_denominator (N • m) (gradeCoeff k a) i
      (by simp only [Finsupp.nsmul_apply,nsmul_eq_mul,hi,mul_zero]) e h

/-- Every finite Laurent coefficient in the nonnegative total-degree cone
with no negative exponent outside the denominator is an actual Rees
homogeneous fraction. A common denominator is chosen without fixing a
single homogeneous degree for its polynomial coefficient. -/
theorem actual_rees_laurent_code_lifts_to_grade_fraction
    (m : Fin 3 →₀ ℕ) (F : (Fin 3 → ℤ) →₀ k)
    (hD : ∀ e ∈ F.support, 0 ≤ planeSignedDegree e)
    (hF : ∀ e ∈ F.support, ∀ i : Fin 3, m i = 0 → 0 ≤ e i) :
    ∃ (N : ℕ) (a : grade k (N*m.degree)), fractionCode k m N a = F := by
  obtain ⟨N,_hN,P,hP⟩ := plane_finite_laurent_exists_literal_common_denominator m F 0 hF
  have hp : P ∈ origin k ^ (N*m.degree) := by
    apply (MvPolynomial.mem_pow_idealOfVars_iff (N*m.degree) P).mpr
    intro ex he
    have hCoeff : F (planeFractionExponent (N • m) ex) ≠ 0 := by
      rw [← hP]
      change Finsupp.embDomain (planeFractionExponent (N • m))
        (AddMonoidAlgebra.coeff P) (planeFractionExponent (N • m) ex) ≠ 0
      rw [Finsupp.embDomain_apply_self]
      exact MvPolynomial.mem_support_iff.mp he
    have hd := hD _ (Finsupp.mem_support_iff.mpr hCoeff)
    rw [plane_fraction_exponent_has_difference_degree,plane_denominator_nsmul_degree] at hd
    exact_mod_cast (sub_nonneg.mp hd)
  refine ⟨N,gradeOfCoeff k P hp,?_⟩
  change planeFractionLaurent (N • m) (gradeCoeff k (gradeOfCoeff k P hp)) = F
  rw [gradeCoeff_gradeOfCoeff]
  exact hP

end
end BiranII.NativeThreeReesLaurentFraction
