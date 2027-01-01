import EPIPaperISexticOriginalCobleDVRSecondEulerMixedNativeRows
import EPIPaperISexticOriginalCobleDVRSecondEulerMixedNativePolynomial

/-! The original normalized mixed-axis ratio is genuinely nonconstant
on the actual common native τ polynomial chart. Consequently the
finite reference ratio does not vanish identically there (for either
axis), and its principal localization is nonempty. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev I (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V
private abbrev B (V : (Y K).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K (v K) V
private abbrev i := originalCobleDVRSecondCenterInclusion K (v K)
private abbrev W (b : Bool) := originalCobleDVRSecondEulerActualCommonBinaryOpen K b
private abbrev T₀ (b : Bool) := originalCobleDVRSecondEulerActualCommonPlaneOpen K b
private abbrev f (V : (Y K).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K (v K) V
private abbrev π := originalCobleDVRFirstProjection K (v K)
private abbrev k (b : Bool) : Fin 2 := if b then 0 else 1

variable (A : D K) (Q : OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A)
variable (P : OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q)
variable (b : Bool) (T : OriginalCobleDVRSecondPhysicalAxisChosenData K (v K) b)
variable (V : (Y K).affineOpens) (h₀ : V≤U K A) (h₁ : V≤T.r.U)
variable (x : G K) (hx : i K x∈V.val)
variable (hW : ⊤≤(f K V)⁻¹ᵁ W K b) (hT : V.val≤(π K)⁻¹ᵁ T₀ K b)
private abbrev t := originalCobleDVRSecondEulerMixedTauIndex K b T V h₁ x hx
private abbrev s := originalCobleDVRSecondEulerMixedFiniteIndex K A Q V h₀ x hx
private abbrev F := originalCobleDVRSecondEulerMixedAxisIndex K b T V h₁ x hx
private abbrev N := nativeExceptionalChartRing (I K V) (t K b T V h₁ x hx)
private abbrev e := nativeExceptionalChartBase (I K V) (t K b T V h₁ x hx)
private abbrev w (s' : actualReesIndex (I K V)) :=
  nativeExceptionalChartQuotient (I K V) (t K b T V h₁ x hx)
    (reesChartRatio (I K V) (t K b T V h₁ x hx) s')
private abbrev a' := originalCobleDVRSecondPhysicalAxisRestrictedScale K (v K) b T V h₁
private abbrev d' := originalCobleDVRSecondPhysicalAxisRestrictedDen K (v K) b T V h₁
private abbrev c' := (originalCobleDVRSecondAxisNativePolyRead K (v K) V (W K b) hW (k b) (commonBinaryOpen_le_axis K b))
  (originalCobleDVRSecondAxisEulerNumerator K b)*(↑((d' K b T V h₁)⁻¹) : B K V)
private abbrev r := originalCobleDVRSecondEulerMixedAxisNormalizedRatio K b T V h₁ x hx hW

theorem originalCobleDVRSecondEulerMixedAxisNormalizedRatio_not_constant (c : B K V) :
    r K b T V h₁ x hx hW ≠ e K b T V h₁ x hx c := by
  let _ : IsDomain (B K V) := originalCobleDVRSecondEuler_common_native_centre_domain K V x hx
  obtain ⟨E,hC,hF⟩ := originalCobleDVRSecondEuler_mixed_native_tau_polynomial K b T V h₁ x hx
  let a := a' K b T V h₁
  let c₀ := c' K b T V h₁ hW
  let β := e K b T V h₁ x hx
  have hE : E (r K b T V h₁ x hx hW)=Polynomial.C (a : B K V)*Polynomial.X-Polynomial.C c₀ := by
    change E (β (a : B K V)*w K b T V h₁ x hx (F K b T V h₁ x hx)-β c₀)=_
    rw [map_sub,map_mul,hC,hC,hF]
  intro h
  have hP : (Polynomial.C (a : B K V)*Polynomial.X-Polynomial.C c₀ : (B K V)[X])=Polynomial.C c :=
    hE.symm.trans ((congrArg E h).trans (hC c))
  have hz := congrArg (fun z : (B K V)[X] => z.coeff 1) hP
  have hA : (Polynomial.C (a : B K V)*Polynomial.X : (B K V)[X]).coeff 1=(a : B K V) :=
    (Polynomial.coeff_C_mul_X _ 1).trans (ite_eq_left rfl)
  have hC₀ : (Polynomial.C c₀ : (B K V)[X]).coeff 1=0 := by
    rw [Polynomial.coeff_C,ite_eq_right Nat.one_ne_zero]
  have hC₁ : (Polynomial.C c : (B K V)[X]).coeff 1=0 := by
    rw [Polynomial.coeff_C,ite_eq_right Nat.one_ne_zero]
  have hz' : (a : B K V)=0 := by
    change (Polynomial.C (a : B K V)*Polynomial.X-Polynomial.C c₀ : (B K V)[X]).coeff 1=
      (Polynomial.C c : (B K V)[X]).coeff 1 at hz
    rw [Polynomial.coeff_sub,hA,hC₀,hC₁,sub_zero] at hz
    exact hz
  exact a.ne_zero hz'

abbrev originalCobleDVRSecondEulerMixedReferenceRatio : N K b T V h₁ x hx :=
  w K b T V h₁ x hx (s K A Q V h₀ x hx)

include P hW hT in
theorem originalCobleDVRSecondEulerMixedReferenceRatio_ne_zero :
    originalCobleDVRSecondEulerMixedReferenceRatio K A Q b T V h₀ h₁ x hx ≠ 0 := by
  let w₀ := originalCobleDVRSecondEulerMixedReferenceRatio K A Q b T V h₀ h₁ x hx
  let β := e K b T V h₁ x hx
  let r₀ := r K b T V h₁ x hx hW
  have H := originalCobleDVRSecondEulerMixedNativeRows K A Q P b T V h₀ h₁ x hx hW hT
  intro hz
  change w₀=0 at hz
  cases b
  · change r₀=w₀ at H
    exact originalCobleDVRSecondEulerMixedAxisNormalizedRatio_not_constant K false T V h₁ x hx hW 0
      (H.trans (hz.trans (map_zero β).symm))
  · let y := originalCobleDVRSecondAxisNativePolyRead K (v K) V (W K true) hW 1
      (originalCobleDVRSecondEulerActualCommonBinaryOpen_le_Z K true) Polynomial.X
    have hR : r₀=(β y)^2*(1+(β y)^2*w₀) := H.2.1
    have hR' : r₀=β (y^2) := by
      rw [hR,hz,mul_zero,add_zero,mul_one,map_pow]
    exact originalCobleDVRSecondEulerMixedAxisNormalizedRatio_not_constant K true T V h₁ x hx hW (y^2) hR'

abbrev OriginalCobleDVRSecondEulerMixedReferenceLocalization :=
  Localization.Away (originalCobleDVRSecondEulerMixedReferenceRatio K A Q b T V h₀ h₁ x hx)

include P hW hT in
theorem originalCobleDVRSecondEulerMixedReferenceLocalization_domain :
    IsDomain (OriginalCobleDVRSecondEulerMixedReferenceLocalization K A Q b T V h₀ h₁ x hx) := by
  let _ : IsDomain (N K b T V h₁ x hx) := originalCobleDVRSecondEuler_mixed_native_tau_domain K b T V h₁ x hx
  exact Localization.Away.isDomain (originalCobleDVRSecondEulerMixedReferenceRatio_ne_zero K A Q P b T V h₀ h₁ x hx hW hT)

end EPIPaperISexticProj.E0AlgebraicSpecialization
