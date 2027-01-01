import EPIPaperISexticOriginalCobleOppositeMatchingLeading
import EPICobleSignedMatchingPolynomialLinear
import EPICobleBivariateCoefficientTransposeLinear
import Mathlib.Algebra.Polynomial.Eval.SMul

/-! The literal original paired J-a=J-b rows of (13.3) are linear in
the true opposite polynomial. Keep signed u and the exact original
branch labels. The actual geometric pair equality is a separate gate. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open Polynomial EPIPaperI.CobleWBranchSeries
open EPI.CobleOppositeMatchingPolynomialNormalization EPI.CobleBivariatePolynomialCoefficientTable
open scoped BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a (i : ActualE0BranchIndex) := originalCobleEulerAllBranchParameter K i
private abbrev P := originalCobleEulerAllBranchPolynomial K

def originalCobleOppositeMatchingJLinear (i : ActualE0BranchIndex) (h p : ℕ)
    (u₀ : ℤ) (w : ℕ) (φ : K) : WChartRing K →ₗ[K] K[X] :=
  (oppositeSignedMatchingPolynomialLinear (a K i) (originalCobleOppositeLeadingGraphC K i)
    ((P K).eval (-a K i)) φ h w u₀).comp
      (LinearMap.pi fun j : Fin (h+1) =>
        (Polynomial.leval ((a K i)^2)).comp (bivariateBaseCoefficientLinear K p j.val))

theorem original_Coble_opposite_matching_J_linear_readback (i : ActualE0BranchIndex)
    (h p : ℕ) (u₀ : ℤ) (w : ℕ) (φ : K) (G : WChartRing K) :
    originalCobleOppositeMatchingJLinear K i h p u₀ w φ G =
      originalCobleOppositeMatchingJ K i G h p u₀ w φ :=
  opposite_signed_matching_polynomial_linear_readback
    (a K i) (originalCobleOppositeLeadingGraphC K i) ((P K).eval (-a K i))
      φ h w u₀ (fun j => (bivariateBaseCoefficient K G p j.val).eval ((a K i)^2))

abbrev OriginalCobleOppositePairRowIndex (h t : ℕ) :=
  ActualE0PairIndex × Fin (min h (t/2)+1)

def originalCobleOppositePairRowsLinear (h p t w : ℕ) (u₀ : ℤ)
    (φ : ActualE0BranchIndex → K) :
    WChartRing K →ₗ[K] (OriginalCobleOppositePairRowIndex h t → K) :=
  LinearMap.pi fun j =>
    (Polynomial.lcoeff K j.2.val).comp
      (originalCobleOppositeMatchingJLinear K (false,j.1) h p u₀ w (φ (false,j.1)) -
        originalCobleOppositeMatchingJLinear K (true,j.1) h p u₀ w (φ (true,j.1)))

theorem original_Coble_opposite_pair_rows_readback (h p t w : ℕ) (u₀ : ℤ)
    (φ : ActualE0BranchIndex → K) (G : WChartRing K) (j : OriginalCobleOppositePairRowIndex h t) :
    originalCobleOppositePairRowsLinear K h p t w u₀ φ G j =
      (originalCobleOppositeMatchingJ K (false,j.1) G h p u₀ w (φ (false,j.1))).coeff j.2.val -
      (originalCobleOppositeMatchingJ K (true,j.1) G h p u₀ w (φ (true,j.1))).coeff j.2.val := by
  change (originalCobleOppositeMatchingJLinear K (false,j.1) h p u₀ w (φ (false,j.1)) G -
    originalCobleOppositeMatchingJLinear K (true,j.1) h p u₀ w (φ (true,j.1)) G).coeff j.2.val = _
  rw [Polynomial.coeff_sub,original_Coble_opposite_matching_J_linear_readback,
    original_Coble_opposite_matching_J_linear_readback]

theorem original_Coble_opposite_pair_rows_Ker_iff
    (h p t w : ℕ) (u₀ : ℤ) (φ : ActualE0BranchIndex → K) (G : WChartRing K) :
    G ∈ (originalCobleOppositePairRowsLinear K h p t w u₀ φ).ker ↔
      ∀ (i : ActualE0PairIndex) (k : Fin (min h (t/2)+1)),
        (originalCobleOppositeMatchingJ K (false,i) G h p u₀ w (φ (false,i))).coeff k.val =
        (originalCobleOppositeMatchingJ K (true,i) G h p u₀ w (φ (true,i))).coeff k.val := by
  rw [LinearMap.mem_ker]
  constructor
  · intro he i k
    have h : originalCobleOppositePairRowsLinear K h p t w u₀ φ G (i,k) = 0 := congrFun he (i,k)
    rw [original_Coble_opposite_pair_rows_readback] at h
    exact sub_eq_zero.mp h
  · intro hcoeff
    funext j
    exact (original_Coble_opposite_pair_rows_readback K h p t w u₀ φ G j).trans
      (sub_eq_zero.mpr (hcoeff j.1 j.2))

end EPIPaperISexticProj.E0AlgebraicSpecialization
