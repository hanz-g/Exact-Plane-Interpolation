import EPIPaperISexticOriginalCobleCubicActualGammaAFiniteNumerator
import EPIPaperISexticOriginalCobleCubicPairProductCancellation

/-! The cubic through the other nine nodes has the exact residual equation
on the actual original normalized Γ_A. It is multiplied by its actual
omitted-pair factor and actual plane denominator; the result is the
same all-twenty-branch conductor, not simply a function with the same zeros. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj EPI.CobleOriginalBinaryDehomogeneousDegree
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem original_coble_cubic_exact_paired_cancellation_on_GammaA
    (i : ActualE0PairIndex) (p : planeGrade K 3) (k : K)
    (hp : originalCobleCubicDehomPullback K p =
      Polynomial.C k * originalCobleCubicOtherBranchProduct K i) :
    let z := actualAChartXZPolynomial K
    let A := originalCobleCubicActualFiniteAdenominator K
    let f := originalCobleAffineNormalizationFromPlane K (originalCobleCubicOnOldAffinePlane K p)
    z (originalCobleCubicSelectedPairFactor K i) * A^3 * f =
      algebraMap K (SrcA K) k * z (originalCobleEulerAllBranchPolynomial K) := by
  let z := actualAChartXZPolynomial K
  let A := originalCobleCubicActualFiniteAdenominator K
  let f := originalCobleAffineNormalizationFromPlane K (originalCobleCubicOnOldAffinePlane K p)
  let Q := originalCobleCubicSelectedPairFactor K i
  let N := originalCobleCubicDehomPullback K p
  let P := originalCobleEulerAllBranchPolynomial K
  have hP : Q * N = Polynomial.C k * P := original_same_cubic_pair_factor_cancels_to_P20 K i p k hp
  calc
    z Q * A^3 * f = z Q * (f*A^3) := by ac_rfl
    _ = z Q * z N := congrArg (fun x : SrcA K => z Q*x) (original_coble_cubic_exact_finite_A_numerator K p)
    _ = z (Q*N) := (map_mul z _ _).symm
    _ = z (Polynomial.C k * P) := congrArg z hP
    _ = _ := (map_mul z _ _).trans (congrArg (fun x : SrcA K => x*z P) (z.commutes k))

end EPIPaperISexticProj.E0AlgebraicSpecialization
