import EPIPaperISexticOriginalCobleActualEiPhysicalNormalLocalCoefficient

/-! Transfer the exact same chosen local old-normal coefficient to
the literal total-space oldEquation and squared radius frames.
The scalar unit is the one fixed by its actual included value. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme.Modules BiranII
open EPI.ActualSiteTensorSection EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualIdealRegularFrame
open EPI.ActualNativePulledIdealGeneratorFrameBasis EPI.ActualNativeRegularIdealPullback
open EPIPaperI.CobleSecondBlowupChart
open EPI.ActualNativeRestrictedCommonFrame EPI.ActualNativePulledFrameUnit EPI.ActualNativeAmbientHomCoefficientOverlap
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
private abbrev j := originalCobleDVRSecondActualOldAmbientInclusion K (v K)
private abbrev π := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev α := originalCobleDVRActualGammaAFrameUnitSection K (A₀ K) (A₀ K).α
private abbrev C (i : Fin 10) := OriginalCobleActualEiWeightedChart K (v K) i
private abbrev V (i : Fin 10) (r : C K i) := j K ⁻¹ᵁ r.A.val
private abbrev hR (i : Fin 10) (r : C K i) (hT : r.A.val≤(T K).val) :=
  original_coble_actual_Ei_physical_normal_first_open K i r hT
private abbrev hP (i : Fin 10) (r : C K i) (hT : r.A.val≤(T K).val) :=
  (original_coble_actual_old_cofinal_preimage_of_first_open K (v K) (U K) r.A.val (hR K i r hT)).trans
    (originalCobleDVRActualGammaAOldImageInPlaneFrame K (A₀ K))

private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev N := originalCobleDVRSecondActualOldAmbientIdeal K (v K)
private abbrev W₀ := (originalCobleDVRSecondGlobalWToSecond K (v K)).ker
private abbrev G₀ := originalCobleStrictTransformIdeal K
private abbrev u₀ := originalCobleDVRActualGammaAFrameUnitSection K (A₀ K)
  (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p₀ := originalCobleGluedOldProjection K
private abbrev l (i : Fin 10) := pullback.fst (p₀ K) (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K (v K) i
private abbrev W (i : Fin 10) (r : C K i) := f K i ⁻¹ᵁ r.A.val
private abbrev J₂ := originalCobleDVRSecondPulledFirstExceptionalIdeal K (v K)
private abbrev Z (i : Fin 10) := originalCobleOldGammaExceptionalUnion K i
private abbrev z (i : Fin 10) := originalCobleOldGammaExceptionalUnionInclusion K i
private abbrev D (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i
private abbrev L (i : Fin 10) : (E K i).Modules := (Scheme.Modules.pullback (l K i)).obj (G₀ K).sheaf
private abbrev N₀ : (S K).Modules := (Scheme.Modules.pullback (j K)).obj (N K).sheaf
private abbrev N' (i : Fin 10) : (E K i).Modules := (Scheme.Modules.pullback (l K i)).obj (N₀ K)
private abbrev H (i : Fin 10) : (E K i).Modules := (Scheme.Modules.pullback (l K i)).obj ((J K)^2).sheaf

theorem original_coble_actual_Ei_physical_normal_local_prescribed_frame_value
    (G : OriginalCobleActualEulerPhysicalCommonData K) (i : Fin 10)
    (F : OriginalCobleEiPhysicalCubicCalibrationData K (v K) i)
    (r : C K i) (hT : r.A.val≤(T K).val)
    (hOld : V K i r≤originalCobleOldEiCubicContactNeighbourhood K i F.c)
    (hr : r.radius=(S₂ K).presheaf.map (homOfLE hT).op G.radius)
    (hw : r.oldEquation=(S₂ K).presheaf.map (homOfLE hT).op G.oldEquation) :
    let X : (E K i).Modules := (Scheme.Modules.pullback (f K i)).obj (N K).sheaf
    let Y : (E K i).Modules := (Scheme.Modules.pullback (f K i)).obj ((J₂ K)^2).sheaf
    let eN : X ≅ Y := originalCobleActualEiCalibratedWeightOneIso K (v K) i F.eNorm F.radiusIso
    let bN : O (W K i r).toScheme ≅ X.restrict (W K i r).ι :=
      pullbackOpenFrame (f K i) r.A.val (N K).sheaf
        (generatorOpenIso (N K) r.A r.oldEquation r.old_regular.left r.old_ideal r.A.val le_rfl)
    let bY : O (W K i r).toScheme ≅ Y.restrict (W K i r).ι :=
      pullbackOpenFrame (f K i) r.A.val ((J₂ K)^2).sheaf
        (originalCobleActualEiRadiusPowerFrame K (v K) i r 2)
    let bu := originalCobleActualEiPhysicalNormalLocalProductUnit K i F.c r hT hOld
    let s : Γ(E K i,W K i r) := (l K i).app (V K i r) (↑bu⁻¹ : Γ(S K,V K i r))
    eN.hom.app (W K i r) (ambientCompatibleFrameSection X (W K i r) bN)=
      s • ambientCompatibleFrameSection Y (W K i r) bY := by
  obtain ⟨_,hAff,hReg,hJ⟩ := original_coble_actual_Ei_chart_radius_generates_regularly_on_old K (v K) i r
  let eB := originalCobleActualEiPrescribedTauOldFrame K (A₀ K) (Q K) i r hT
  let bu := originalCobleActualEiPhysicalNormalLocalProductUnit K i F.c r hT hOld
  let s : Γ(E K i,W K i r) := (l K i).app (V K i r) (↑bu⁻¹ : Γ(S K,V K i r))
  have hTup := original_coble_actual_Ei_physical_normal_local_tau_values K G i r hT hw
  have hs := original_coble_actual_Ei_physical_normal_local_coefficient K G i F r hT hOld hr hw hAff hReg hJ
  exact original_coble_actual_Ei_calibrated_weight_one_frame_value K (v K) i
    F.eNorm F.radiusIso F.radius_same_inclusion r hAff hReg hJ eB hTup.2.1 s hs

end EPIPaperISexticProj.E0AlgebraicSpecialization
