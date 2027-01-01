import EPIPaperISexticOriginalCobleDVRActualGammaAReciprocalEulerOrderedData
import EPIPaperISexticOriginalCobleDVRActualGammaAReciprocalCoordinate
import EPIPaperICobleSecondNativeTauEulerRows

/-! On the *whole* original Γ_A native τ-chart, the two genuine ordered
pairs have the same τ index and their Euler rows differ by the unit y².
All coefficients are the specified original finite and reciprocal
coordinates of the very same A/Q data. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII EPIOneMarkedRees HomogeneousLocalization
open EPIPaperI.CobleSecondBlowupChart
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev C := originalCobleActualGammaAFiniteEulerChart K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev S (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A
private abbrev I (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev q (A : D K) := Ideal.Quotient.mk (I K A)
private abbrev d := originalCobleDVRSelectedReesDenominator K (v K) (C K).t (1 : Plane K)
private abbrev τ := originalCobleDVRReesAwayCoeff K (v K) (d K) (MvPolynomial.C (PowerSeries.X : PowerSeries K))
private abbrev g (A : D K) := A.α*A.g+A.b*τ K
private abbrev R (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : D K) (Q : R K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q

theorem originalCobleDVRActualGammaA_whole_native_tau_Euler_rows
    (A : D K) (Q : R K A) (P₀ : P K A Q) :
    let X := nativeExceptionalChartBase (I K A) Q.t (originalCobleDVRActualGammaAReciprocalCoordinate K A)
    let Y := nativeExceptionalChartBase (I K A) Q.t (q K A (S K A A.y))
    let w := nativeExceptionalChartQuotient (I K A) Q.t (reesChartRatio (I K A) Q.t Q.s)
    let wInf := nativeExceptionalChartQuotient (I K A) Q.t (reesChartRatio (I K A) Q.t P₀.s)
    X^2*wInf-1=Y^2*w ∧ wInf=Y^2*(1+Y^2*w) ∧ IsUnit (Y^2) := by
  let s := S K A
  let y := s A.y
  have ht : Q.t.val=s (τ K) := Q.ht.trans
    (originalCobleDVRCanonicalNativeGammaUnitOpen_actual_tau K (v K) (C K).t (A.α*A.y)).symm
  have hs : Q.s.val=s (g K A) := Q.hs
  have he : P₀.s.val=y^2*(Q.t.val+y^2*Q.s.val) := by
    calc
      P₀.s.val=s (A.y^4*g K A+A.y^2*τ K) := P₀.hs
      _ = y^4*s (g K A)+y^2*s (τ K) :=
        (map_add s _ _).trans (congrArg₂ (· + ·)
          ((map_mul s _ _).trans (congrArg (fun z => z*s (g K A)) (map_pow s A.y 4)))
          ((map_mul s _ _).trans (congrArg (fun z => z*s (τ K)) (map_pow s A.y 2))))
      _ = y^4*Q.s.val+y^2*Q.t.val := congrArg₂ (· + ·)
        (congrArg (fun z => y^4*z) hs.symm) (congrArg (fun z => y^2*z) ht.symm)
      _ = _ := by ring
  have hm : P₀.s.val-y^2*(Q.t.val+y^2*Q.s.val)∈(I K A)^2 :=
    (congrArg (fun z => z∈(I K A)^2) (sub_eq_zero.mpr he)).mpr ((I K A)^2).zero_mem
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (originalCobleDVRActualGammaAReciprocalCoordinate K A)
  have hx' : q K A x=originalCobleDVRActualGammaAReciprocalCoordinate K A := hx
  have hxy : q K A x*q K A y=1 :=
    (congrArg (fun z => z*q K A y) hx').trans (originalCobleDVRActualGammaA_reciprocal_mul_y K A)
  have H := nativeExceptional_tau_Euler_rows_common_scale (I K A) Q.t Q.s P₀.s x y hxy hm
  let b := nativeExceptionalChartBase (I K A) Q.t
  let w := nativeExceptionalChartQuotient (I K A) Q.t (reesChartRatio (I K A) Q.t Q.s)
  let r := nativeExceptionalChartQuotient (I K A) Q.t (reesChartRatio (I K A) Q.t P₀.s)
  change (b (q K A x))^2*r-1=(b (q K A y))^2*w ∧
    r=(b (q K A y))^2*(1+(b (q K A y))^2*w) ∧ IsUnit ((b (q K A y))^2) at H
  rw [hx'] at H
  exact H

end EPIPaperISexticProj.E0AlgebraicSpecialization
