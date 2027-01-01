import EPIPaperISexticOriginalCobleDVRSecondWLocalNormalizedNativeRows
import EPIPaperISexticOriginalCobleDVRActualGammaAReciprocalEulerOrderedPairExact
import EPIPaperISexticOriginalCobleDVRActualGammaACoefficientNontrivial
import EPIPaperISexticOriginalCobleDVRActualGammaAReciprocalEulerProjection

/-! The true Γ_A reciprocal local native row supports on horizontal
X, using the actual chosen reciprocal ordered pair Q.t,P.s rather
than the finite row. This choice is required for the native target
frame to have the original horizontal y² transition. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev Q (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev R (A : D K) (Q₀ : Q K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q₀
private abbrev B (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev δ (A : D K) := originalCobleDVRActualGammaAReciprocalEulerDelta K A
private abbrev P (A : D K) (Q₀ : Q K A) (R₀ : R K A Q₀) :=
  originalCobleDVRSecondW_axisEulerProjection K (v K) (U K A) Q₀.t R₀.s R₀.R 1 0 (δ K A) true

set_option maxRecDepth 1600 in
theorem original_Coble_DVR_GammaA_actual_reciprocal_normalized_native_rows
    (A : D K) (Q₀ : Q K A) (R₀ : R K A Q₀) :
    Nonempty (OriginalCobleWLocalNativeEulerRow K (v K) (U K A) Q₀.t R₀.s (P K A Q₀ R₀) 0 (δ K A) (-1)) ∧
    Nonempty (OriginalCobleWLocalNativeEulerRow K (v K) (U K A) Q₀.t R₀.s (P K A Q₀ R₀) 1 1 0) := by
  let _ : Nontrivial (B K A) := original_Coble_DVR_actual_GammaA_centre_coefficient_nontrivial K A
  obtain ⟨hI,ht,hs⟩ := original_Coble_DVR_GammaA_reciprocal_ordered_native_pair_exact K A Q₀ R₀
  simpa only [Units.val_one,neg_zero,mul_one,mul_zero,sub_zero] using
    original_Coble_W_local_reciprocal_normalized_native_rows K (v K) (U K A) Q₀.t R₀.s R₀.R hI ht hs
      (1 : (B K A)ˣ) 0 (δ K A)

end EPIPaperISexticProj.E0AlgebraicSpecialization
