import EPIPaperISexticOriginalCobleDVRSecondWLocalNormalizedNativeRows
import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteEulerOrderedPairExact
import EPIPaperISexticOriginalCobleDVRActualGammaACoefficientNontrivial
import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteEulerProjection
import EPIPaperICobleStandardBinaryAffineNormalizeIdentity

/-! Actual finite Euler native rows on the chosen whole Γ_A cut of the
same moving physical frame A,Q. The normalized axis (1,0) is exactly
the original finite local Euler map, and its two genuine row supports
have coefficients (1,0) and (δ,1). -/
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
private abbrev C (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev R (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev B (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (C K A)
private abbrev δ (A : D K) := originalCobleDVRActualGammaAFiniteEulerDelta K A
private abbrev P (A : D K) (Q : R K A) :=
  originalCobleDVRSecondW_axisEulerProjection K (v K) (C K A) Q.t Q.s Q.R 1 0 (δ K A) false
private abbrev P₀ (A : D K) (Q : R K A) :=
  originalCobleDVRSecondW_localEulerProjection K (v K) (C K A) Q.t Q.s Q.R (δ K A)

set_option maxRecDepth 1600 in
theorem original_Coble_DVR_GammaA_finite_axis_normalizer_is_actual_local
    (A : D K) (Q : R K A) : P K A Q = P₀ K A Q := by
  let _ : Algebra K (B K A) := (originalCobleDVRSecondCentreActualKRing K (v K) (C K A)).toAlgebra
  let N := (standardBinaryAffineNormalizeIso (B K A) (1 : (B K A)ˣ) 0).hom
  let E := (standardBinaryEulerChangeIso (B K A) (δ K A)).hom
  let S := standardBinaryScalarProjection K (B K A)
  have hN : N=𝟙 (standardBinaryProj (B K A)) := standardBinaryAffineNormalizeIso_one_zero (B K A)
  calc
    _ = Q.R.E.hom≫N≫E≫S := original_Coble_W_local_normalized_finite_axis_arrow K (v K) (C K A)
      Q.t Q.s Q.R 1 0 (δ K A)
    _ = Q.R.E.hom≫E≫S := by rw [hN,Category.id_comp]
    _ = _ := rfl

set_option maxRecDepth 1600 in
theorem original_Coble_DVR_GammaA_actual_finite_normalized_native_rows
    (A : D K) (Q : R K A) :
    Nonempty (OriginalCobleWLocalNativeEulerRow K (v K) (C K A) Q.t Q.s (P K A Q) 0 1 0) ∧
    Nonempty (OriginalCobleWLocalNativeEulerRow K (v K) (C K A) Q.t Q.s (P K A Q) 1 (δ K A) 1) := by
  let _ : Nontrivial (B K A) := original_Coble_DVR_actual_GammaA_centre_coefficient_nontrivial K A
  obtain ⟨hI,ht,hs⟩ := original_Coble_DVR_GammaA_ordered_native_pair_exact K A Q
  simpa only [Units.val_one,neg_zero,mul_one,mul_zero,sub_zero] using
    original_Coble_W_local_finite_normalized_native_rows K (v K) (C K A) Q.t Q.s Q.R hI ht hs
      (1 : (B K A)ˣ) 0 (δ K A)

end EPIPaperISexticProj.E0AlgebraicSpecialization
