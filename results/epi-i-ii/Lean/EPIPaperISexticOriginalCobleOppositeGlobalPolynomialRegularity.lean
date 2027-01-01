import EPIPaperISexticOriginalCobleOppositeRatFuncCompletion
import EPICobleFractionalOrderTransfer
import EPIPaperICobleWBranchGraphRowMarkedDivisibility

/-! Rational inverse coefficients with literal denominator P₂^t
are polynomials once regular at all twenty actual completed
determinant fibres. This proves the finite-point patching rather
than invoking an unspecified global rational-section extension. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPI.CobleFractionalOrderTransfer EPIPaperI.CobleWBranchSeries
open scoped BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a (b : ActualE0BranchIndex) := (originalCobleEulerAllBranchParameter K b)^2
private abbrev into := algebraMap (Polynomial K) (RatFunc K)
private abbrev p₂ := originalCobleOppositeP2Fraction K

theorem original_coble_opposite_completed_regularity_gives_local_polynomial_factor
    (t : ℕ) (N : Polynomial K) (f : RatFunc K)
    (hN : into K N = (p₂ K)^t * f) (b : ActualE0BranchIndex)
    (hf : FractionalAtLeast (cobleCompletionInto K) PowerSeries.X 0
        (originalCobleOppositeCompletedRatMap K b f)) :
    (Polynomial.X - Polynomial.C (a K b))^t ∣ N := by
  obtain ⟨q,hq⟩ := hf
  simp only [pow_zero,one_mul] at hq
  let R := originalCobleOppositeLocalP2Residual K b
  let e := cobleCompletionInto K
  let j := originalCobleOppositeCompletedRatMap K b
  have hMap := congrArg j hN
  change j (into K N) = j ((p₂ K)^t*f) at hMap
  rw [map_mul,map_pow,show j (p₂ K) = e (PowerSeries.X * R) from
      (original_coble_completed_ratio_p2 K b).trans
        (congrArg e (originalCobleOppositeLocalP2_factor K b)),
    show j f = e q from hq,← map_pow,← map_mul] at hMap
  have hPoly : j (into K N) = e (translateYToSeries K (a K b) N) :=
    cobleRatFuncToCompletion_polynomial K _ N
  have hEq := (IsFractionRing.injective (PowerSeries K) (CobleCompletedZFrac K))
    (hPoly.symm.trans hMap)
  have hDiv : (PowerSeries.X : PowerSeries K)^t ∣ translateYToSeries K (a K b) N :=
    ⟨R^t*q,by rw [hEq,mul_pow,mul_assoc]⟩
  exact shifted_linear_factor_pow_dvd_of_series_coeff K (a K b) N t
    (fun n hn => PowerSeries.X_pow_dvd_iff.mp hDiv n hn)

theorem original_coble_opposite_P2_denominator_cleared_of_twenty_completed_regularity
    (t : ℕ) (N : Polynomial K) (f : RatFunc K)
    (hN : into K N = (p₂ K)^t * f)
    (hReg : ∀ b : ActualE0BranchIndex,
      FractionalAtLeast (cobleCompletionInto K) PowerSeries.X 0
        (originalCobleOppositeCompletedRatMap K b f)) :
    ∃ p : Polynomial K, f = into K p ∧ N = (originalCobleOppositeP2 K)^t * p := by
  classical
  let g (b : ActualE0BranchIndex) := Polynomial.X - Polynomial.C (a K b)
  have hC : Pairwise (fun b c : ActualE0BranchIndex => IsCoprime ((g b)^t) ((g c)^t)) := by
    intro b c hbc
    have hne : a K b - a K c ≠ 0 := sub_ne_zero.mpr (fun h => hbc (twenty_squares K h))
    have h : IsCoprime (g b) (g c) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr hne)
    exact h.pow
  obtain ⟨p,hp⟩ := Fintype.prod_dvd_of_coprime hC
    (fun b => original_coble_opposite_completed_regularity_gives_local_polynomial_factor K t N f hN b (hReg b))
  have hProd : (∏ b : ActualE0BranchIndex, (g b)^t) = (originalCobleOppositeP2 K)^t :=
    Finset.prod_pow Finset.univ t g
  have hP : N = (originalCobleOppositeP2 K)^t*p := hp.trans (congrArg (fun r : Polynomial K => r*p) hProd)
  refine ⟨p,?_,hP⟩
  apply mul_left_cancel₀ (pow_ne_zero t (originalCobleOppositeP2Fraction_ne_zero K))
  exact hN.symm.trans (by
    have hm := congrArg (into K) hP
    simpa only [map_mul,map_pow] using hm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
