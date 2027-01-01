import EPIPaperISexticOriginalCobleOppositeRectangleWeights
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Literal monomial evaluation of the normalized pair rows (13.3),
using exactly the same original branch parameter, denominator and
leading coefficient. Pure algebra; no modular rank evaluation. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj Polynomial
open EPIPaperI.CobleWBranchSeries EPI.CobleBivariatePolynomialCoefficientTable
open EPI.ProductTwistCoefficientBox
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev rectPairParam (i : ActualE0BranchIndex) := originalCobleEulerAllBranchParameter K i
private abbrev rectPairP20 := originalCobleEulerAllBranchPolynomial K
private abbrev rectPairC (i : ActualE0BranchIndex) := originalCobleOppositeLeadingGraphC K i
private abbrev rectPairFormA (i : ActualE0BranchIndex) := paramPolynomial (RingHom.id K) (rectPairParam K i) (formA K)
private abbrev rectPairDen (i : ActualE0BranchIndex) (w : ℕ) (u₀ : ℤ) :=
  ((rectPairP20 K).eval (-rectPairParam K i))^(-u₀).toNat / (((rectPairP20 K).eval (-rectPairParam K i))^u₀.toNat*(rectPairFormA K i)^w)

omit [CharZero K] [IsAlgClosed K] in
theorem original_Coble_rectangle_monomial_base_coefficient (p i j k : ℕ) (hj : j≤p) :
    bivariateBaseCoefficient K (originalCobleRectangleMonomial K i j) p k =
      if k=i then Polynomial.X^j else 0 := by
  unfold bivariateBaseCoefficient
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
  · rw [originalCobleRectangleMonomial,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
      ite_eq_left rfl,mul_one,Polynomial.coeff_X_pow]
    by_cases hk : k=i
    · simp only [ite_eq_left hk,map_one,one_mul]
    · simp only [ite_eq_right hk,map_zero,zero_mul]
  · intro l _ hl
    rw [originalCobleRectangleMonomial,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
      ite_eq_right hl,mul_zero,Polynomial.coeff_zero,map_zero,zero_mul]

theorem original_Coble_rectangle_monomial_J_polynomial (h p w : ℕ) (u₀ : ℤ)
    (i : ActualE0BranchIndex) (r : Grid h p) :
    originalCobleOppositeManuscriptJPolynomial K i
      (originalCobleRectangleMonomial K r.1.val r.2.val) h p w u₀ =
      Polynomial.C (rectPairDen K i w u₀*(rectPairParam K i)^(r.1.val+2*r.2.val))*
        (((((1:K[X])-Polynomial.X)^r.1.val*((1:K[X])+Polynomial.X)^(h-r.1.val))).comp
          (Polynomial.C (rectPairC K i)*Polynomial.X)) := by
  classical
  have hj : r.2.val≤p := by omega
  have hComp :
      (((((1:K[X])-Polynomial.X)^r.1.val*((1:K[X])+Polynomial.X)^(h-r.1.val))).comp
        (Polynomial.C (rectPairC K i)*Polynomial.X)) =
      (1-Polynomial.C (rectPairC K i)*Polynomial.X)^r.1.val*
        (1+Polynomial.C (rectPairC K i)*Polynomial.X)^(h-r.1.val) := by
    simp only [Polynomial.mul_comp,Polynomial.pow_comp,Polynomial.sub_comp,
      Polynomial.add_comp,Polynomial.one_comp,Polynomial.X_comp]
  unfold originalCobleOppositeManuscriptJPolynomial originalCobleOppositeBranchRowNumerator
  rw [Finset.sum_eq_single_of_mem r.1 (Finset.mem_univ r.1)]
  · rw [original_Coble_rectangle_monomial_base_coefficient K p r.1.val r.2.val r.1.val hj,
      ite_eq_left rfl,Polynomial.eval_X_pow,hComp]
    let A := rectPairParam K i
    let c₀ := rectPairC K i
    let D := rectPairDen K i w u₀
    change Polynomial.C D * (Polynomial.C ((A^2)^r.2.val) *
        (1+Polynomial.C c₀*Polynomial.X)^(h-r.1.val) *
        (Polynomial.C A*(1-Polynomial.C c₀*Polynomial.X))^r.1.val) =
      Polynomial.C (D*A^(r.1.val+2*r.2.val)) *
        ((1-Polynomial.C c₀*Polynomial.X)^r.1.val*
          (1+Polynomial.C c₀*Polynomial.X)^(h-r.1.val))
    have hPow : (Polynomial.C A*(1-Polynomial.C c₀*Polynomial.X))^r.1.val =
      Polynomial.C (A^r.1.val)*(1-Polynomial.C c₀*Polynomial.X)^r.1.val := by
      rw [mul_pow, map_pow]
    rw [hPow, pow_add, pow_mul]
    simp only [map_mul]
    ring
  · intro k _ hk
    have hne : k.val≠r.1.val := fun he => hk (Fin.ext he)
    rw [original_Coble_rectangle_monomial_base_coefficient K p r.1.val r.2.val k.val hj,
      ite_eq_right hne,Polynomial.eval_zero,map_zero,zero_mul,zero_mul]

theorem original_Coble_rectangle_monomial_J_coefficient (h p w : ℕ) (u₀ : ℤ)
    (i : ActualE0BranchIndex) (r : Grid h p) (k : ℕ) :
    (originalCobleOppositeManuscriptJPolynomial K i
      (originalCobleRectangleMonomial K r.1.val r.2.val) h p w u₀).coeff k =
      (((1-Polynomial.X)^r.1.val*(1+Polynomial.X)^(h-r.1.val) : K[X]).coeff k) *
        ((rectPairParam K i)^(r.1.val+2*r.2.val)*(rectPairC K i)^k*rectPairDen K i w u₀) := by
  rw [original_Coble_rectangle_monomial_J_polynomial K h p w u₀ i r,
    Polynomial.coeff_C_mul,Polynomial.comp_C_mul_X_coeff]
  ring

end EPIPaperISexticProj.E0AlgebraicSpecialization
