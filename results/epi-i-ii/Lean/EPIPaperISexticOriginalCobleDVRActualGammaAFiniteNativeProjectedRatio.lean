import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteEulerLocalCompatibility
import EPIPaperISexticOriginalCobleDVRActualGammaANativeEulerRowsNonzero
import EPIPaperISexticOriginalCobleDVRSecondWFiniteEulerChartContainment
import EPIPaperISexticOriginalCobleDVRSecondWFinitePhysicalOverlapProjectedRatioElement

/-! The actual chosen Γ_A finite projection yields the closed native
exceptional overlap fraction on the same original W from the corrected
row τ+δg; nonzero and containment both supplied by genuine original
data. The only remaining input is the genuine global-to-local p_z
compatibility on actual Γ_A. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIOneMarkedRees HomogeneousLocalization BiranII EPIPaperI.CobleSecondBlowupChart
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev C := originalCobleActualGammaAFiniteEulerChart K
private abbrev B := originalCobleActualGammaAFiniteEulerRing K (C K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev f (A : D K) := A.α*A.y
private abbrev U (A : D K) := originalCobleDVRCanonicalNativeGammaUnitAffineOpen K (v K) (C K).t (f K A)
private abbrev E (A : D K) := (originalCobleDVRCanonicalNativeGammaUnitSections K (v K) (C K).t (f K A)).hom.hom
private abbrev I (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev a := originalCobleGammaConormalAChart K
private abbrev q := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev j (A : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
private abbrev R (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A


private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev δ (A : D K) := (originalCobleDVRActualGammaAFrameUnitSection K A A.y)^2
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev D₀ := Proj.basicOpen (grade K) (MvPolynomial.X (0 : Fin 2))
private abbrev coord := Proj.awayToSection (grade K) (MvPolynomial.X (0 : Fin 2))
  (TauCeti.MvPolynomial.awayXRatio (R := K) 0 1)
attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion

def originalCobleDVRActualGammaAFiniteCorrectedNativeRow (A : D K) (Q : R K A) :
    actualReesIndex (I K A) :=
  finiteEulerNativeRow (I K A) Q.s Q.t (δ K A)
    (original_Coble_DVR_GammaA_native_Euler_rows_nonzero K A Q (δ K A)).1

theorem original_Coble_DVR_GammaA_finite_native_projected_ratio
    (A : D K) (Q : R K A) (p_z : W K ⟶ Proj (grade K))
    (h : pullback.snd (a K) (q K) ≫ p_z = originalCobleDVRActualGammaAFiniteEulerProjection K A Q) :
    let t' := originalCobleDVRActualGammaAFiniteCorrectedNativeRow K A Q
    letI : IsOpenImmersion (originalCobleDVRSecondGlobalAmbientNativeOverlap K (v K) (U K A) Q.s t') :=
      originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion K (v K) (U K A) Q.s t'
    let T := originalCobleDVRSecondGlobalWToSecond K (v K) ⁻¹ᵁ
      originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K (v K) (U K A) Q.s t'
    let D' := originalCobleWNativeOverlapRatioElementData K (v K) (U K A) Q.s t'
    ∃ hT : T ≤ p_z ⁻¹ᵁ D₀ K, D'.closed = T.topIso.inv (p_z.appLE (D₀ K) T hT (coord K)) := by
  let hRow := (original_Coble_DVR_GammaA_native_Euler_rows_nonzero K A Q (δ K A)).1
  let hLocal := original_Coble_DVR_actual_GammaA_local_Euler_compatibility K A Q p_z h
  let h₀ := original_Coble_W_native_g_chart_in_finite_Euler_open K (v K) (U K A)
    Q.t Q.s Q.R (originalCobleDVRActualGammaAFiniteEulerDelta K A)
  let t' := originalCobleDVRActualGammaAFiniteCorrectedNativeRow K A Q
  let _ : IsOpenImmersion (originalCobleDVRSecondGlobalAmbientNativeOverlap K (v K) (U K A) Q.s t') :=
    originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion K (v K) (U K A) Q.s t'
  let e := (nativeExceptionalFibreChart (I K A) Q.s ≫
    (originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K (v K) (U K A)).isoPullback.hom) ≫
      originalCobleDVRSecondW_localEulerProjection K (v K) (U K A) Q.t Q.s Q.R
        (originalCobleDVRActualGammaAFiniteEulerDelta K A)
  let hArrow := original_Coble_W_finite_overlap_projects_to_actual_local_Euler_arrow K (v K)
    (U K A) Q.t Q.s Q.R (δ K A) hRow p_z hLocal
  let hT := original_Coble_W_native_overlap_local_projection_contained K (v K) (U K A)
    Q.s t' p_z e hArrow (D₀ K) h₀
  exact ⟨hT,original_Coble_W_finite_physical_overlap_ratio_element_projected K (v K) (U K A)
    Q.t Q.s Q.R (δ K A) hRow p_z hLocal h₀⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
