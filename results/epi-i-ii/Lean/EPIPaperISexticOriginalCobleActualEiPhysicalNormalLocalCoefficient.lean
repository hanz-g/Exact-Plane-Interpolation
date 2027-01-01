import EPIPaperISexticOriginalCobleActualEiPhysicalNormalLocalCubicTensorValue

/-! Cancel the actual τ/cubic tensor frames at the chosen old chart.
Only the already checked same-unit cubic tensor value and one native
τ value are combined; the final total-space frame is separate. -/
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

theorem original_coble_actual_Ei_physical_normal_local_coefficient
    (G : OriginalCobleActualEulerPhysicalCommonData K) (i : Fin 10)
    (F : OriginalCobleEiPhysicalCubicCalibrationData K (v K) i)
    (r : C K i) (hT : r.A.val≤(T K).val)
    (hOld : V K i r≤originalCobleOldEiCubicContactNeighbourhood K i F.c)
    (hr : r.radius=(S₂ K).presheaf.map (homOfLE hT).op G.radius)
    (hw : r.oldEquation=(S₂ K).presheaf.map (homOfLE hT).op G.oldEquation)
    (hAff : IsAffineOpen (V K i r))
    (hReg : IsRegular ((j K).app r.A.val r.radius))
    (hJ : (J K).ideal (⟨V K i r,hAff⟩ : (S K).affineOpens)=
      Ideal.span {((j K).app r.A.val r.radius)}) :
    let _eA := originalCobleActualEiPrescribedTauExceptionalFrame K (A₀ K) (Q K) i r hT
    let eB := originalCobleActualEiPrescribedTauOldFrame K (A₀ K) (Q K) i r hT
    let eG := originalCobleActualEiPrescribedTauGammaFrame K (A₀ K) (Q K) i r hT
    let eJ := originalCobleActualEiPhysicalNormalLocalRadiusSquareFrame K i r hAff hReg hJ
    let bN := pullbackOpenFrame (l K i) (V K i r) (N₀ K)
      (pullbackOpenFrame (j K) r.A.val (N K).sheaf eB)
    let bH := pullbackOpenFrame (l K i) (V K i r) ((J K)^2).sheaf eJ
    let _bL := pullbackOpenFrame (l K i) (V K i r) (G₀ K).sheaf eG
    let _eZ := originalCobleOldCubicFrameOnUnionFromAmbient K i
      (originalCobleOldCubicFrameNeighbourhood K i F.c) F.a F.ha F.cubicFrame
    let bu := originalCobleActualEiPhysicalNormalLocalProductUnit K i F.c r hT hOld
    let s : Γ(E K i,W K i r) := (l K i).app (V K i r) (↑bu⁻¹ : Γ(S K,V K i r))
    ambientNativeHomFrameCoefficient F.eNorm.hom (W K i r) bN bH=s := by
  let eA := originalCobleActualEiPrescribedTauExceptionalFrame K (A₀ K) (Q K) i r hT
  let eB := originalCobleActualEiPrescribedTauOldFrame K (A₀ K) (Q K) i r hT
  let eG := originalCobleActualEiPrescribedTauGammaFrame K (A₀ K) (Q K) i r hT
  let eJ := originalCobleActualEiPhysicalNormalLocalRadiusSquareFrame K i r hAff hReg hJ
  let bN := pullbackOpenFrame (l K i) (V K i r) (N₀ K)
    (pullbackOpenFrame (j K) r.A.val (N K).sheaf eB)
  let bH := pullbackOpenFrame (l K i) (V K i r) ((J K)^2).sheaf eJ
  let bL := pullbackOpenFrame (l K i) (V K i r) (G₀ K).sheaf eG
  let eZ := originalCobleOldCubicFrameOnUnionFromAmbient K i
    (originalCobleOldCubicFrameNeighbourhood K i F.c) F.a F.ha F.cubicFrame
  let bu := originalCobleActualEiPhysicalNormalLocalProductUnit K i F.c r hT hOld
  let s : Γ(E K i,W K i r) := (l K i).app (V K i r) (↑bu⁻¹ : Γ(S K,V K i r))
  have hTup := original_coble_actual_Ei_physical_normal_local_tau_values K G i r hT hw
  have hτvalue := F.tau_read r.A.val eA eB eG hTup.1 hTup.2.2.2
  have hB := original_coble_actual_Ei_physical_normal_local_cubic_tensor_value K G i F r hT hOld hr hw hAff hReg hJ
  exact original_coble_actual_Ei_normal_scalar_of_tau_and_cubic_values K (v K) i
    F.eτ eZ F.F F.eNorm (W K i r) bN bH bL s (F.normal_trace (W K i r) bN bH bL) hτvalue hB

end EPIPaperISexticProj.E0AlgebraicSpecialization
