import EPIPaperISexticOriginalCobleDVRActualGammaASameFrameCommonRows
import EPIPaperICobleSecondNativeTauEulerRows

/-! Actual native τ-chart Euler rows on the same original Γ_A frame:
both rows are read after physical restriction of the one selected D.
The rescaling coefficient is precisely the two binary axis coordinates
x=X₁/X₀ and y=X₀/X₁ on the same actual quotient of the centre. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open EPIOneMarkedRees HomogeneousLocalization
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev J (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V
private abbrev q (V : (Y K).affineOpens) := Ideal.Quotient.mk (J K V)
private abbrev L (A : D K) (V : (Y K).affineOpens) (hV : V≤U K A) :=
  (originalCobleDVRSecondAffineRestriction K (v K) hV).hom.comp (originalCobleDVRActualGammaAFrameUnitSection K A)
private abbrev C := originalCobleActualGammaAFiniteEulerChart K
private abbrev d := originalCobleDVRSelectedReesDenominator K (v K) (C K).t (1 : Plane K)
private abbrev τ := originalCobleDVRReesAwayCoeff K (v K) (d K) (MvPolynomial.C (PowerSeries.X : PowerSeries K))
private abbrev g (A : D K) := A.α*A.g+A.b*τ K
private abbrev S := Proj (grade K)
private abbrev X (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i : Poly K)
private abbrev f (V : (Y K).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K (v K) V

theorem originalCobleDVRActualGammaA_same_frame_native_tau_rows
    (A : D K) (V : (Y K).affineOpens) (hV : V≤U K A)
    (W : (S K).Opens) (hW : ⊤≤(f K V)⁻¹ᵁ W) (hX : W≤X K 0) (hZ : W≤X K 1)
    (t s z : actualReesIndex (J K V))
    (ht : t.val=L K A V hV (τ K))
    (hs : s.val=L K A V hV (g K A))
    (hz : z.val=L K A V hV (A.y^4*g K A+A.y^2*τ K)) :
    let X := nativeExceptionalChartBase (J K V) t
      (originalCobleDVRSecondAxisNativePolyRead K (v K) V W hW 0 hX Polynomial.X)
    let Y := nativeExceptionalChartBase (J K V) t
      (originalCobleDVRSecondAxisNativePolyRead K (v K) V W hW 1 hZ Polynomial.X)
    let w := nativeExceptionalChartQuotient (J K V) t (reesChartRatio (J K V) t s)
    let v := nativeExceptionalChartQuotient (J K V) t (reesChartRatio (J K V) t z)
    X^2*v-1=Y^2*w ∧ v=Y^2*(1+Y^2*w) ∧ IsUnit (Y^2) := by
  let y := L K A V hV A.y
  let B := nativeExceptionalChartBase (J K V) t
  let w := nativeExceptionalChartQuotient (J K V) t (reesChartRatio (J K V) t s)
  let r := nativeExceptionalChartQuotient (J K V) t (reesChartRatio (J K V) t z)
  obtain ⟨x,hx,hy,_,hM,_⟩ :=
    originalCobleDVRActualGammaA_same_frame_common_euler_rows K A V hV W hW hX hZ
  have hxy : q K V x*q K V y=1 := (congrArg₂ (· * ·) hx hy).trans
    (originalCobleDVRSecondAxisNative_actual_reciprocal_coordinates K (v K) V W hW hX hZ)
  have hm : z.val-y^2*(t.val+y^2*s.val)∈(J K V)^2 :=
    (congrArg (fun b => b∈(J K V)^2)
      (congrArg₂ (· - ·) hz (congrArg (fun b => y^2*b)
        (congrArg₂ (· + ·) ht (congrArg (fun b => y^2*b) hs))))).mpr hM
  have H := nativeExceptional_tau_Euler_rows_common_scale (J K V) t s z x y hxy hm
  change (B (q K V x))^2*r-1=(B (q K V y))^2*w ∧
    r=(B (q K V y))^2*(1+(B (q K V y))^2*w) ∧ IsUnit ((B (q K V y))^2) at H
  rw [hx,hy] at H
  exact H

end EPIPaperISexticProj.E0AlgebraicSpecialization
