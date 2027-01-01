import EPIPaperISexticOriginalCobleActualEiPhysicalNormalLocalOperands
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualIdealRegularFrame
open EPI.ActualNativeRegularProductPullback EPI.ActualNativeLaurentChartReadback
open BiranII EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A₀ K)
private abbrev S₂ := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev S := OriginalCobleGluedOldArm K
private abbrev T := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K)
  (originalCobleDVRActualGammaAFiniteCentralPair K (A₀ K) (Q K))
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev j := originalCobleDVRSecondActualOldAmbientInclusion K (v K)
private abbrev π := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev p₀ := originalCobleGluedOldProjection K
private abbrev l (i : Fin 10) := pullback.fst (p₀ K) (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K (v K) i
private abbrev J₂ := originalCobleDVRSecondPulledFirstExceptionalIdeal K (v K)
private abbrev N := originalCobleDVRSecondActualOldAmbientIdeal K (v K)
private abbrev α := originalCobleDVRActualGammaAFrameUnitSection K (A₀ K) (A₀ K).α
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev C (i : Fin 10) := OriginalCobleActualEiWeightedChart K (v K) i

private abbrev u₀ := originalCobleDVRActualGammaAFrameUnitSection K (A₀ K)
  (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev I := (originalCobleDVRSecondCenter K (v K)).ideal (U K)
private abbrev R₀ := CommRingCat.of (actualReesChart (I K) (Q K).s)
private abbrev g₀ := originalCobleDVRSecondGlobalDegreeOneArrow K (v K) (U K) (Q K).s

theorem literal_original_coble_actual_Ei_physical_normal_radius_trace
    (G : OriginalCobleActualEulerPhysicalCommonData K) (i : Fin 10)
    (r : C K i) (hT : r.A.val≤(T K).val)
    (hr : r.radius=(S₂ K).presheaf.map (homOfLE hT).op G.radius) :
    let hR := hT.trans (original_Coble_actual_GammaA_corrected_g_over_first_open K (A₀ K) (Q K))
    r.radius=(π K).appLE (U K).val r.A.val hR (u₀ K) :=
  original_coble_actual_Ei_physical_normal_radius_trace K G i r hT hr

theorem literal_original_coble_actual_Ei_physical_normal_old_read
    (G : OriginalCobleActualEulerPhysicalCommonData K) :
    ∀ h : (⊤ : (Spec (R₀ K)).Opens)≤(g₀ K)⁻¹ᵁ (T K).val,
      (Scheme.ΓSpecIso (R₀ K)).hom ((g₀ K).appLE (T K).val ⊤ h G.oldEquation) =
        reesChartRatio (I K) (Q K).s (Q K).t :=
  original_coble_actual_Ei_physical_normal_old_read K G

theorem literal_original_coble_actual_Ei_physical_normal_local_proof_goal :
    OriginalCobleActualEiPhysicalNormalLocalProofGoal K ↔
      (∀ (G : OriginalCobleActualEulerPhysicalCommonData K) (i : Fin 10)
        (F : OriginalCobleEiPhysicalCubicCalibrationData K (v K) i)
        (r : C K i) (hT : r.A.val≤(T K).val)
        (_hOld : j K ⁻¹ᵁ r.A.val≤originalCobleOldEiCubicContactNeighbourhood K i F.c)
        (_hr : r.radius=(S₂ K).presheaf.map (homOfLE hT).op G.radius)
        (_hw : r.oldEquation=(S₂ K).presheaf.map (homOfLE hT).op G.oldEquation),
        OriginalCobleActualEiPhysicalNormalLocalFrameAssertion K i F r hT) :=
  Iff.rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
