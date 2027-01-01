import EPIPaperISexticOriginalCobleDVRSecondGammaACommonPolynomialRead
import EPIPaperISexticOriginalCobleDVRSecondEulerCorrectionDenominator
import EPIPaperISexticOriginalCobleDVRSecondWPhysicalAxisEuler

/-! The rational correction obtained from the chosen actual moving
Γ_A coframe is exactly the same polynomial ratio as the finite
punctured-axis correction on an actual common affine. Denominator units
come from that affine's true conductor-complement opening. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev S := Proj (grade K)
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev f (U : (Y K v).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K v U
private abbrev Z := Proj.basicOpen (grade K) (coordZ K)
private abbrev p (i : Fin 3) : K[X] := Polynomial.X-Polynomial.C (originalCobleEulerPoleParameter K i)
private abbrev Q : K[X] := p K 0*p K 1*p K 2

theorem originalCobleDVRSecondGammaA_finite_common_correction_read
    (U : (Y K v).affineOpens) (r : SrcA K →+* D K v U)
    (hr : Spec.map (CommRingCat.ofHom r) ≫ originalCobleGammaConormalAChart K =
      originalCobleDVRSecondCenterAffineChart K v U)
    (V : (S K).Opens) (hV : ⊤≤(f K v U) ⁻¹ᵁ V) (hZ : V≤Z K)
    (d : (D K v U)ˣ)
    (hd : (d : D K v U)=
      originalCobleDVRSecondAxisNativeRead K v U V hV (originalCobleGammaEulerPoleValue K 1 0 V hZ) *
      originalCobleDVRSecondAxisNativeRead K v U V hV (originalCobleGammaEulerPoleValue K 1 1 V hZ) *
      originalCobleDVRSecondAxisNativeRead K v U V hV (originalCobleGammaEulerPoleValue K 1 2 V hZ))
    (J P : SrcA K)
    (h : literalRatPointSource K J=(literalRatPointSource K P)^2*originalCobleActualEulerThreePoleRational K) :
    let F := originalCobleDVRSecondAxisNativePolyRead K v U V hV 1 hZ
    r J=(r P)^2*(F (originalCobleDVRSecondAxisEulerNumerator K false)*(↑(d⁻¹) : D K v U)) := by
  let F := originalCobleDVRSecondAxisNativePolyRead K v U V hV 1 hZ
  let N := originalCobleDVRSecondAxisEulerNumerator K false
  let δ := F N*(↑(d⁻¹) : D K v U)
  have hP₀ (i : Fin 3) := originalCobleDVRSecondAxisNativePole_finite K v U V hV hZ i
  have hQ : F (Q K)=(d : D K v U) :=
    (map_mul F _ _).trans ((congrArg (fun z => z*F (p K 2)) (map_mul F _ _)).trans
      ((congrArg₂ (· * ·) (congrArg₂ (· * ·) (hP₀ 0).symm (hP₀ 1).symm) (hP₀ 2).symm).trans hd.symm))
  have hRead (p : K[X]) : F p=r (actualAChartXZPolynomial K p) :=
    originalCobleDVRSecondAxisNativePolyRead_from_actual_GammaA K v U r hr V hV hZ p
  have hdRead : r (actualAChartXZPolynomial K (Q K))=(d : D K v U) :=
    (hRead (Q K)).symm.trans hQ
  have hUnit : IsUnit (r (actualAChartXZPolynomial K (Q K))) := hdRead.symm ▸ d.isUnit
  have hc : δ*r (actualAChartXZPolynomial K (Q K))=r (actualAChartXZPolynomial K N) := by
    calc
      _ = F N*(↑(d⁻¹) : D K v U)*(d : D K v U) := congrArg (fun z => δ*z) hdRead
      _ = F N := by rw [mul_assoc,Units.inv_mul,mul_one]
      _ = _ := hRead N
  exact originalCobleActualGammaA_Euler_correction_under_affine_read K r J P δ h hUnit hc

end EPIPaperISexticProj.E0AlgebraicSpecialization
