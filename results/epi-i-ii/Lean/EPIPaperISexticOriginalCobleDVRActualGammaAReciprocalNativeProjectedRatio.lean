import EPIPaperISexticOriginalCobleDVRActualGammaAReciprocalEulerLocalCompatibility
import EPIPaperISexticOriginalCobleDVRActualGammaAReciprocalNativeCorrectedRow
import EPIPaperISexticOriginalCobleDVRSecondWReciprocalPhysicalOverlapProjectedRatioElement

/-! The actual whole Γ_A reciprocal Euler projection is the one from the exact
ordered first-affine pair. Cancel only the certified base-change iso to
transport a genuine global projection's local compatibility to the
native coefficient chart; no global Euler projection is asserted. -/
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
private abbrev δ (A : D K) := (originalCobleDVRActualGammaAReciprocalCoordinateLift K A)^2
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev D₁ := Proj.basicOpen (grade K) (MvPolynomial.X (1 : Fin 2))
private abbrev coord := Proj.awayToSection (grade K) (MvPolynomial.X (1 : Fin 2))
  (TauCeti.MvPolynomial.awayXRatio (R := K) 1 0)
attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion

theorem original_Coble_DVR_GammaA_reciprocal_native_projected_ratio
    (A : D K) (Q : R K A) (P : OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q)
    (p_z : W K ⟶ Proj (grade K))
    (h : pullback.snd (a K) (q K) ≫ p_z = originalCobleDVRActualGammaAReciprocalEulerProjection K A Q P) :
    let t' := originalCobleDVRActualGammaAReciprocalCorrectedNativeRow K A Q P
    letI : IsOpenImmersion (originalCobleDVRSecondGlobalAmbientNativeOverlap K (v K) (U K A) P.s t') :=
      originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion K (v K) (U K A) P.s t'
    let T := originalCobleDVRSecondGlobalWToSecond K (v K) ⁻¹ᵁ
      originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K (v K) (U K A) P.s t'
    let D' := originalCobleWNativeOverlapRatioElementData K (v K) (U K A) P.s t'
    ∃ hT : T ≤ p_z ⁻¹ᵁ D₁ K, D'.closed = T.topIso.inv (p_z.appLE (D₁ K) T hT (coord K)) := by
  let hRow := original_Coble_DVR_GammaA_reciprocal_native_row_nonzero K A Q P (δ K A)
  have hδ : Ideal.Quotient.mk (I K A) (δ K A) = originalCobleDVRActualGammaAReciprocalEulerDelta K A :=
    (map_pow (Ideal.Quotient.mk (I K A)) _ _).trans
      (congrArg (·^2) (originalCobleDVRActualGammaA_reciprocal_lift_eq K A))
  have hLocal : pullback.snd (j K A) (q K) ≫ p_z =
      originalCobleDVRSecondW_localReciprocalEulerProjection K (v K) (U K A) Q.t P.s P.R
        (Ideal.Quotient.mk (I K A) (δ K A)) :=
    (original_Coble_DVR_actual_GammaA_local_reciprocal_Euler_compatibility K A Q P p_z h).trans
      (congrArg (originalCobleDVRSecondW_localReciprocalEulerProjection K (v K) (U K A) Q.t P.s P.R)
        hδ.symm)
  let h₀ := original_Coble_W_native_gInfinity_chart_in_reciprocal_Euler_open K (v K) (U K A)
    Q.t P.s P.R (Ideal.Quotient.mk (I K A) (δ K A))
  let t' := originalCobleDVRActualGammaAReciprocalCorrectedNativeRow K A Q P
  let _ : IsOpenImmersion (originalCobleDVRSecondGlobalAmbientNativeOverlap K (v K) (U K A) P.s t') :=
    originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion K (v K) (U K A) P.s t'
  let e := (nativeExceptionalFibreChart (I K A) P.s ≫
    (originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K (v K) (U K A)).isoPullback.hom) ≫
      originalCobleDVRSecondW_localReciprocalEulerProjection K (v K) (U K A) Q.t P.s P.R
        (Ideal.Quotient.mk (I K A) (δ K A))
  let hArrow := original_Coble_W_reciprocal_overlap_projects_to_actual_local_Euler_arrow K (v K)
    (U K A) Q.t P.s P.R (δ K A) hRow p_z hLocal
  let hT := original_Coble_W_native_overlap_local_projection_contained K (v K) (U K A)
    P.s t' p_z e hArrow (D₁ K) h₀
  exact ⟨hT,original_Coble_W_reciprocal_physical_overlap_ratio_element_projected K (v K) (U K A)
    Q.t P.s P.R (δ K A) hRow p_z hLocal h₀⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
