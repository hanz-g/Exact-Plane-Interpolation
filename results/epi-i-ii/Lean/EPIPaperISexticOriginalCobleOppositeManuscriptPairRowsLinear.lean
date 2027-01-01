import EPIPaperISexticOriginalCobleOppositeManuscriptJDefinitions
import EPICobleBivariateCoefficientTransposeLinear
import Mathlib.Algebra.Polynomial.Eval.SMul

/-! Exact (13.3) pair rows as literal K-linear maps on the original
opposite polynomial, retaining signed u, original a and c_a and the
manuscript denominator. No arbitrary coefficient representative is
chosen. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj Polynomial EPIPaperI.CobleWBranchSeries
open EPI.CobleBivariatePolynomialCoefficientTable
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a (i : ActualE0BranchIndex) := originalCobleEulerAllBranchParameter K i
private abbrev P := originalCobleEulerAllBranchPolynomial K
private abbrev H (i : ActualE0BranchIndex) := paramPolynomial (RingHom.id K) (a K i) (formA K)
private abbrev c (i : ActualE0BranchIndex) := originalCobleOppositeLeadingGraphC K i

def originalCobleOppositeManuscriptJLinear
    (i : ActualE0BranchIndex) (h p varpi : ℕ) (u₀ : ℤ) : WChartRing K →ₗ[K] K[X] :=
  ∑ j : Fin (h+1),
    ((Polynomial.leval ((a K i)^2)).comp (bivariateBaseCoefficientLinear K p j.val)).smulRight
      (Polynomial.C (((P K).eval (-a K i))^(-u₀).toNat /
        (((P K).eval (-a K i))^u₀.toNat*(H K i)^varpi)) *
        (1+Polynomial.C (c K i)*Polynomial.X)^(h-j.val) *
        (Polynomial.C (a K i)*(1-Polynomial.C (c K i)*Polynomial.X))^j.val)

theorem original_Coble_opposite_manuscript_J_linear_readback
    (i : ActualE0BranchIndex) (h p varpi : ℕ) (u₀ : ℤ) (G : WChartRing K) :
    originalCobleOppositeManuscriptJLinear K i h p varpi u₀ G =
      originalCobleOppositeManuscriptJPolynomial K i G h p varpi u₀ := by
  unfold originalCobleOppositeManuscriptJLinear originalCobleOppositeManuscriptJPolynomial
    originalCobleOppositeBranchRowNumerator
  rw [LinearMap.sum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [LinearMap.smulRight_apply,LinearMap.comp_apply,Polynomial.leval_apply,Polynomial.smul_eq_C_mul]
  change Polynomial.C ((bivariateBaseCoefficient K G p j.val).eval ((a K i)^2)) * _ = _
  ring

abbrev OriginalCobleManuscriptPairRowIndex (h t : ℕ) :=
  ActualE0PairIndex × Fin (min h (t/2)+1)

def originalCobleOppositeManuscriptPairRowsLinear
    (h p t varpi : ℕ) (u₀ : ℤ) :
    WChartRing K →ₗ[K] (OriginalCobleManuscriptPairRowIndex h t → K) :=
  LinearMap.pi (fun r =>
    (Polynomial.lcoeff K r.2.val).comp
      (originalCobleOppositeManuscriptJLinear K (false,r.1) h p varpi u₀ -
        originalCobleOppositeManuscriptJLinear K (true,r.1) h p varpi u₀))

theorem original_Coble_manuscript_pair_rows_linear_readback
    (h p t varpi : ℕ) (u₀ : ℤ) (G : WChartRing K) (r : OriginalCobleManuscriptPairRowIndex h t) :
    originalCobleOppositeManuscriptPairRowsLinear K h p t varpi u₀ G r =
      (originalCobleOppositeManuscriptJPolynomial K (false,r.1) G h p varpi u₀).coeff r.2.val -
      (originalCobleOppositeManuscriptJPolynomial K (true,r.1) G h p varpi u₀).coeff r.2.val := by
  change (originalCobleOppositeManuscriptJLinear K (false,r.1) h p varpi u₀ G -
    originalCobleOppositeManuscriptJLinear K (true,r.1) h p varpi u₀ G).coeff r.2.val = _
  rw [Polynomial.coeff_sub,original_Coble_opposite_manuscript_J_linear_readback,
    original_Coble_opposite_manuscript_J_linear_readback]

theorem original_Coble_manuscript_pair_rows_zero_of_equal
    (h p t varpi : ℕ) (u₀ : ℤ) (G : WChartRing K)
    (he : ∀ i : ActualE0PairIndex, ∀ k : ℕ, k ≤ min h (t/2) →
      (originalCobleOppositeManuscriptJPolynomial K (false,i) G h p varpi u₀).coeff k =
      (originalCobleOppositeManuscriptJPolynomial K (true,i) G h p varpi u₀).coeff k) :
    originalCobleOppositeManuscriptPairRowsLinear K h p t varpi u₀ G = 0 := by
  funext r
  rw [original_Coble_manuscript_pair_rows_linear_readback,
    he r.1 r.2.val (Nat.lt_succ_iff.mp r.2.isLt),sub_self]
  rfl

theorem original_Coble_manuscript_pair_row_count (h t : ℕ) :
    Fintype.card (OriginalCobleManuscriptPairRowIndex h t) = 10*(min h (t/2)+1) := by
  rw [Fintype.card_prod,Fintype.card_fin]
  rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
