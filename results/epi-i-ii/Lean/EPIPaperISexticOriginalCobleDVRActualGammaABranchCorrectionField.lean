import EPIPaperISexticOriginalCobleConductorReesChart
import EPIPaperISexticOriginalCobleActualGammaAFiniteCorrectionAssembly
import EPIPaperISexticOriginalCobleOriginalGammaActualCoframeOverlap

/-! The literal branch correction has denominator the square of the same
original twenty-factor generator and numerator the unchanged sextic directional
polynomial with the actual binary A^6 coframe. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open scoped Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev P := originalCobleCoframePolyFiniteA K
private abbrev A := (originalCobleCoframeFormFiniteA K)^6
private abbrev η := literalRatPointSource K

theorem originalCobleDVRActualNormalizedDirectionalRational_native_coeff
    (v : Fin 10 → K × K) (i : Fin 10) :
    originalCobleDVRActualNormalizedDirectionalRational K v i =
      η K (A K * originalCobleAffineNormalizationFromPlane K
        (originalCobleEulerDVRDirectionalPolynomial K v i))/(η K (P K))^2 := by
  let p := originalCobleEulerAllBranchPolynomial K
  let e := algebraMap K[X] (RatFunc K)
  have hD : e (p^2) = (η K (P K))^2 :=
    (map_pow e p 2).trans (congrArg (fun z : RatFunc K => z^2)
      (originalCobleActualA_polynomial_rational K p).symm)
  have hN := originalCobleEulerActualLaurentNumerator_read K v i
  change η K (originalCobleEulerActualLaurentNumerator K v i) / e (p^2) = _
  exact congrArg₂ (fun x y : RatFunc K => x/y) (congrArg (η K) hN) hD

theorem originalCobleDVRActualGammaA_coframe_correction_add_remainder
    (v : Fin 10 → K × K) (i : Fin 10) (H : SrcA K) (c : RatFunc K)
    (hP : P K ≠ 0)
    (h : η K H - η K (originalCobleAffineNormalizationFromPlane K
      (originalCobleEulerDVRDirectionalPolynomial K v i)) = (η K (P K))^2*c) :
    η K (A K)*c + (originalCobleDVRActualNormalizedDirectionalRational K v i
      - originalCobleActualEulerThreePoleRational K) =
        originalCobleActualGammaA_finite_correction_value K (A K*H) := by
  let w := originalCobleAffineNormalizationFromPlane K (originalCobleEulerDVRDirectionalPolynomial K v i)
  let den := (η K (P K))^2
  have hd : den ≠ 0 := pow_ne_zero 2 fun hx =>
    hP (literalRatPointSource_injective K (hx.trans (map_zero (η K)).symm))
  have hH : η K H = η K w + den*c := by
    calc
      _ = η K w+(η K H-η K w) := by ring
      _ = _ := congrArg (fun z : RatFunc K => η K w+z) h
  have hr := originalCobleDVRActualNormalizedDirectionalRational_native_coeff K v i
  have hBranch : originalCobleDVRActualNormalizedDirectionalRational K v i =
      η K (A K)*η K w/den :=
    hr.trans (congrArg (fun z : RatFunc K => z/den) (map_mul (η K) (A K) w))
  have hMap : η K (A K*H) = η K (A K)*(η K w+den*c) :=
    (map_mul (η K) (A K) H).trans (congrArg (fun z : RatFunc K => η K (A K)*z) hH)
  change η K (A K)*c + (_ - originalCobleActualEulerThreePoleRational K) =
    η K (A K*H)/den - originalCobleActualEulerThreePoleRational K
  rw [hBranch,hMap]
  have hc : η K (A K)*(den*c)/den = η K (A K)*c := by
    have hMove : η K (A K)*(den*c) = (η K (A K)*c)*den := by ring
    exact (congrArg (fun z : RatFunc K => z/den) hMove).trans (mul_div_cancel_right₀ _ hd)
  calc
    _ = (η K (A K)*η K w/den + η K (A K)*c)-originalCobleActualEulerThreePoleRational K := by ring
    _ = _ := by rw [mul_add,add_div,hc]

end EPIPaperISexticProj.E0AlgebraicSpecialization
