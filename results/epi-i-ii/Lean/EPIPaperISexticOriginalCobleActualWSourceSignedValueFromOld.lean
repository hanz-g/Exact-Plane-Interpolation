import EPIPaperISexticOriginalCobleActualWSourceSignedIsoSplit

/-! The actual raw selected physical W source generator through the
same canonical signed source iso used by the polynomial charts.
No extra scalar. This combines two exact previously split native
module value computations on the same W open. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativePullbackSections EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev U₀ (A : D K) := originalCobleDVRSecondAffineOldOpen K (v K) (U K A)
private abbrev C (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev j (A : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
private abbrev p := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev i := originalCobleDVRSecondCentralToGlobal K (v K)
private abbrev w := originalCobleDVRSecondGlobalWToCentral K (v K)
private abbrev g := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev a := originalCobleActualStrictTransformInclusion K
private abbrev b := originalCobleDVRSecondWToBinaryGamma K (v K)
private abbrev V (A : D K) := a K ⁻¹ᵁ (U₀ K A).val
private abbrev V' (A : D K) := originalCobleActualGammaABinaryPhysicalOpen K A
private abbrev M (t : ℕ) := ((originalCobleDVRFirstMarkedExceptionalIdeal K (v K))^t).sheaf
private abbrev u (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A
  (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)

private abbrev N (t : ℕ) := ((originalCobleOldExceptionalIdeal K)^t).sheaf
private abbrev S (t : ℕ) : (W K).Modules := (pullback (w K)).obj ((pullback (i K)).obj
  (originalCobleDVRSecondExtendingSource K (v K) t))
private abbrev L (t : ℕ) := Proj.twistingSheaf (grade K) (-((20*t : ℕ) : ℤ))

set_option maxRecDepth 4096 in
theorem original_Coble_actual_W_source_signed_value_from_old
    (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K A = originalCobleGammaConormalAChart K)
    (t : ℕ) (T : (W K).Opens) (hT : T≤g K⁻¹ᵁ V K A) (hT' : T≤b K⁻¹ᵁ V' K A)
    (x : Γ(S K t,T))
    (hx : (originalCobleDVRSecondWSourceIso_from_Gamma K (v K) t).hom.app T x =
      actualNativePullSectionLE (g K) ((pullback (a K)).obj (N K t)) (V K A) T hT
        (actualNativePullSectionLE (a K) (N K t) (U₀ K A).val (V K A) le_rfl
          (originalCobleActualGammaAOldJPowerGeneratorSection K A t))) :
    let hZ := original_Coble_actual_GammaA_binary_physical_open_le_Z K A e he
    (originalCobleDVRSecondWNativeSourceSignedIso K (v K) t).hom.app T x =
      actualNativePullSectionLE (b K) (L K t) (V' K A) T hT'
        (Proj.twistingSheaf.epiThinChartGenerator (-((20*t : ℕ) : ℤ)) (coordZ K) (coordZ_grade K) (V' K A) hZ) := by
  let E := originalCobleDVRSecondWNativeSourceSignedIso K (v K) t
  let a₀ := originalCobleDVRSecondWSourceIso_from_Gamma K (v K) t
  let b₀ := originalCobleActualWOldGammaToSignedSourceIso K t
  have h₀ := original_Coble_actual_W_signed_source_iso_split K t
  have h₂ := original_Coble_actual_W_old_Gamma_to_signed_generator K A e he t T hT hT'
  exact actual_W_source_composed_iso_app_value T E a₀ b₀ h₀ x _ _ hx h₂

end EPIPaperISexticProj.E0AlgebraicSpecialization
