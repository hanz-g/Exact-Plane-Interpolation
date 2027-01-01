import EPIPaperISexticOriginalCobleDVRSecondEulerMixedTauIndices
import EPIPaperISexticOriginalCobleDVRSecondEulerActualMixedAxisConormal
import EPIPaperISexticOriginalCobleDVRActualGammaASameFrameTauRows

/-! The actual off-A normalized axis ratio equals precisely the finite
or reciprocal reference Γ_A ratio inside the *one* common native
exceptional τ-chart of the original family. -/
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
private abbrev q (V : (Y K).affineOpens) := Ideal.Quotient.mk (I K V)
private abbrev i := originalCobleDVRSecondCenterInclusion K (v K)
private abbrev W (b : Bool) := originalCobleDVRSecondEulerActualCommonBinaryOpen K b
private abbrev T₀ (b : Bool) := originalCobleDVRSecondEulerActualCommonPlaneOpen K b
private abbrev f (V : (Y K).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K (v K) V
private abbrev π := originalCobleDVRFirstProjection K (v K)
private abbrev k (b : Bool) : Fin 2 := if b then 0 else 1
private abbrev τ := originalCobleDVRActualGammaAFrameNativeTau K
private abbrev g (A : D K) := A.α*A.g+A.b*τ K
private abbrev L (A : D K) (V : (Y K).affineOpens) (h : V≤U K A) :=
  originalCobleDVRActualGammaAFrameCommonSection K A V h

variable (A : D K) (Q : OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A)
variable (P : OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q)
variable (b : Bool) (T : OriginalCobleDVRSecondPhysicalAxisChosenData K (v K) b)
variable (V : (Y K).affineOpens) (h₀ : V≤U K A) (h₁ : V≤T.r.U)
variable (x : G K) (hx : i K x∈V.val)
variable (hW : ⊤≤(f K V)⁻¹ᵁ W K b) (hT : V.val≤(π K)⁻¹ᵁ T₀ K b)
private abbrev t := originalCobleDVRSecondEulerMixedTauIndex K b T V h₁ x hx
private abbrev s := originalCobleDVRSecondEulerMixedFiniteIndex K A Q V h₀ x hx
private abbrev z := originalCobleDVRSecondEulerMixedReciprocalIndex K A Q P V h₀ x hx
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

abbrev originalCobleDVRSecondEulerMixedAxisNormalizedRatio : N K b T V h₁ x hx :=
  e K b T V h₁ x hx (a' K b T V h₁ : B K V)*w K b T V h₁ x hx (F K b T V h₁ x hx)-
    e K b T V h₁ x hx (c' K b T V h₁ hW)

include hT in
theorem originalCobleDVRSecondEulerMixedAxisNormalizedRatio_eq :
    originalCobleDVRSecondEulerMixedAxisNormalizedRatio K b T V h₁ x hx hW =
      if b then w K b T V h₁ x hx (z K A Q P V h₀ x hx)
      else w K b T V h₁ x hx (s K A Q V h₀ x hx) := by
  obtain ⟨α,hα⟩ := Ideal.Quotient.mk_surjective (a' K b T V h₁ : B K V)
  obtain ⟨c,hc⟩ := Ideal.Quotient.mk_surjective (c' K b T V h₁ hW)
  have H := originalCobleDVRSecondEuler_actual_mixed_axis_conormal K A b T V h₀ h₁ hW hT α c hα hc
  let t' := t K b T V h₁ x hx
  let F' := F K b T V h₁ x hx
  have ht : t'.val=originalCobleDVRSecondAffineTau K (v K) V :=
    originalCobleDVRSecondEulerMixedTauIndex_read K b T V h₁ x hx
  have hs := originalCobleDVRSecondEulerMixedFiniteIndex_frame K A Q V h₀ x hx
  have hz := originalCobleDVRSecondEulerMixedReciprocalIndex_frame K A Q P V h₀ x hx
  let Z : actualReesIndex (I K V) := if b then z K A Q P V h₀ x hx else s K A Q V h₀ x hx
  have hZ : Z.val=(if b then L K A V h₀ (A.y^4*g K A+A.y^2*τ K) else L K A V h₀ (g K A)) := by
    cases b
    · exact hs
    · exact hz
  have h' : Z.val-(α*F'.val-c*t'.val)∈(I K V)^2 := by
    rw [hZ,ht]
    exact H
  have h := nativeExceptional_tau_normalized_ratio (I K V) t' F' Z α c h'
  change w K b T V h₁ x hx Z =
    e K b T V h₁ x hx (q K V α)*w K b T V h₁ x hx F'-
      e K b T V h₁ x hx (q K V c) at h
  rw [hα,hc] at h
  have hZ' : w K b T V h₁ x hx Z =
      if b then w K b T V h₁ x hx (z K A Q P V h₀ x hx)
      else w K b T V h₁ x hx (s K A Q V h₀ x hx) := by
    cases b
    · rfl
    · rfl
  exact h.symm.trans hZ'

include P hT in
theorem originalCobleDVRSecondEulerMixedNativeRows :
    let X := e K b T V h₁ x hx (originalCobleDVRSecondAxisNativePolyRead K (v K) V (W K b) hW 0
      (originalCobleDVRSecondEulerActualCommonBinaryOpen_le_X K b) Polynomial.X)
    let Y := e K b T V h₁ x hx (originalCobleDVRSecondAxisNativePolyRead K (v K) V (W K b) hW 1
      (originalCobleDVRSecondEulerActualCommonBinaryOpen_le_Z K b) Polynomial.X)
    let w₀ := w K b T V h₁ x hx (s K A Q V h₀ x hx)
    let r := originalCobleDVRSecondEulerMixedAxisNormalizedRatio K b T V h₁ x hx hW
    (if b then X^2*r-1=Y^2*w₀ ∧ r=Y^2*(1+Y^2*w₀) ∧ IsUnit (Y^2) else r=w₀) := by
  have H := originalCobleDVRSecondEulerMixedAxisNormalizedRatio_eq K A Q P b T V h₀ h₁ x hx hW hT
  have H₀ := originalCobleDVRActualGammaA_same_frame_native_tau_rows K A V h₀ (W K b) hW
    (originalCobleDVRSecondEulerActualCommonBinaryOpen_le_X K b)
    (originalCobleDVRSecondEulerActualCommonBinaryOpen_le_Z K b)
    (t K b T V h₁ x hx) (s K A Q V h₀ x hx) (z K A Q P V h₀ x hx)
    (originalCobleDVRSecondEulerMixedTauIndex_frame K A b T V h₀ h₁ x hx)
    (originalCobleDVRSecondEulerMixedFiniteIndex_frame K A Q V h₀ x hx)
    (originalCobleDVRSecondEulerMixedReciprocalIndex_frame K A Q P V h₀ x hx)
  cases b
  · exact H
  · change originalCobleDVRSecondEulerMixedAxisNormalizedRatio K true T V h₁ x hx hW=
      w K true T V h₁ x hx (z K A Q P V h₀ x hx) at H
    change _ ∧ _ ∧ _
    rw [H]
    exact H₀

end EPIPaperISexticProj.E0AlgebraicSpecialization
