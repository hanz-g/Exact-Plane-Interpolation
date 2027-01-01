import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteEulerOrderedPairRegular
import EPIPaperISexticOriginalCobleDVRActualGammaACoefficientNontrivial
import EPIPaperICobleSecondNativeEulerShearedRowRatios

/-! Both corrected native Euler rows are nonzero for the actual fixed
native ordered regular pair Q and any chosen coefficient lift. In
particular the original squared-coordinate lift needs no extra
nonzero-row assumption. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open EPIOneMarkedRees HomogeneousLocalization BiranII EPIPaperI.CobleSecondBlowupChart
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev C := originalCobleActualGammaAFiniteEulerChart K
private abbrev B := originalCobleActualGammaAFiniteEulerRing K (C K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev f (A : D K) := A.α*A.y
private abbrev U (A : D K) := originalCobleDVRCanonicalNativeGammaUnitAffineOpen K (v K) (C K).t (f K A)
private abbrev l (A : D K) : B K →+* Localization.Away (f K A) := algebraMap _ _
private abbrev E (A : D K) := (originalCobleDVRCanonicalNativeGammaUnitSections K (v K) (C K).t (f K A)).hom.hom
private abbrev d := originalCobleDVRSelectedReesDenominator K (v K) (C K).t (1 : Plane K)
private abbrev τ := originalCobleDVRReesAwayCoeff K (v K) (d K) (MvPolynomial.C (PowerSeries.X : PowerSeries K))
private abbrev I (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)


private abbrev R (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev J (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V


theorem original_Coble_DVR_GammaA_native_Euler_rows_nonzero
    (A : D K) (Q : R K A) (δ : Γ(Y K,(U K A).val)) :
    Q.t.val+δ*Q.s.val ≠ 0 ∧ δ*Q.s.val-Q.t.val ≠ 0 := by
  let J' := J K (U K A)
  let _ : Nontrivial (Γ(Y K,(U K A).val) ⧸ J') :=
    original_Coble_DVR_actual_GammaA_centre_coefficient_nontrivial K A
  let h := original_Coble_DVR_GammaA_ordered_native_tau_regular K A Q
  exact ⟨finiteEuler_row_nonzero_of_regular J' Q.s Q.t h δ,
    reciprocalEuler_row_nonzero_of_regular J' Q.s Q.t h δ⟩
end EPIPaperISexticProj.E0AlgebraicSpecialization
