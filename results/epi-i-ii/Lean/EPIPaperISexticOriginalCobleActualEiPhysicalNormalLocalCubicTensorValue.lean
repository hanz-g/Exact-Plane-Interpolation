import EPIPaperISexticOriginalCobleActualEiPhysicalNormalLocalTauValues
import EPIPaperISexticOriginalCobleActualEiPhysicalNormalLocalRadiusSquareValue
import EPIPaperISexticOriginalCobleActualEiPhysicalNormalLocalProductUnit
import EPIActualMappedInverseUnitFrameValue

/-! Actual local cubic tensor value on the same old affine, with the
literal chosen product unit. The lower cubic theorem's unit is read
only through its included scalar; the generic inverse-frame value
transport identifies it with the fixed prescribed unit. -/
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

theorem original_coble_actual_Ei_physical_normal_local_cubic_tensor_value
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
    let eJ := originalCobleActualEiPhysicalNormalLocalRadiusSquareFrame K i r hAff hReg hJ
    let eG := originalCobleActualEiPrescribedTauGammaFrame K (A₀ K) (Q K) i r hT
    let eZ := originalCobleOldCubicFrameOnUnionFromAmbient K i
      (originalCobleOldCubicFrameNeighbourhood K i F.c) F.a F.ha F.cubicFrame
    let B : (E K i).Modules := siteTensor (H K i) (L K i)
    let frame : O (W K i r).toScheme ≅ B.restrict (W K i r).ι :=
      actualNativePullbackTensorTargetFrame (l K i) ((J K)^2).sheaf (G₀ K).sheaf (V K i r) eJ eG
    let bu := originalCobleActualEiPhysicalNormalLocalProductUnit K i F.c r hT hOld
    let s : Γ(E K i,W K i r) := (l K i).app (V K i r) (↑bu⁻¹ : Γ(S K,V K i r))
    (originalCobleEiActualCubicTensorFrame K i eZ F.F).hom.app (W K i r)
      (1 : Γ(E K i,W K i r)) =
      s • ambientCompatibleFrameSection B (W K i r) frame := by
  let eJ := originalCobleActualEiPhysicalNormalLocalRadiusSquareFrame K i r hAff hReg hJ
  let eG := originalCobleActualEiPrescribedTauGammaFrame K (A₀ K) (Q K) i r hT
  let eZ := originalCobleOldCubicFrameOnUnionFromAmbient K i
    (originalCobleOldCubicFrameNeighbourhood K i F.c) F.a F.ha F.cubicFrame
  let B : (E K i).Modules := siteTensor (H K i) (L K i)
  let frame : O (W K i r).toScheme ≅ B.restrict (W K i r).ι :=
    actualNativePullbackTensorTargetFrame (l K i) ((J K)^2).sheaf (G₀ K).sheaf (V K i r) eJ eG
  let bu := originalCobleActualEiPhysicalNormalLocalProductUnit K i F.c r hT hOld
  let a₀ := originalCobleActualEiPhysicalNormalOldAlpha K i r hT
  let c₀ := originalCobleActualEiPhysicalNormalOldCubic K i F.c r hT
  let b₀ := (j K).app r.A.val ((π K).appLE (U K).val r.A.val (hR K i r hT) (u₀ K))
  let g := (j K).app r.A.val ((π K).appLE (U K).val r.A.val (hR K i r hT) (Q K).s.val)
  let p : Γ(S K,V K i r)→+*Γ(E K i,W K i r) := ((l K i).app (V K i r)).hom
  have hRes := original_coble_actual_GammaA_cofinal_old_residual K (A₀ K) (Q K) r.A.val (hR K i r hT)
  have hC := original_coble_actual_Ei_physical_normal_old_cubic_isUnit K i F.c r hT hOld
  have hJ' := original_coble_actual_Ei_physical_normal_local_radius_square_value K G i r hT hr hAff hReg hJ
  have hG' := original_coble_actual_Ei_physical_normal_local_gamma_frame_value K G i r hT hw
  have hCube : ∃ w : (Γ(S K,V K i r))ˣ,
      (↑w : Γ(S K,V K i r))=a₀*c₀^2 ∧
      (originalCobleEiActualCubicTensorFrame K i eZ F.F).hom.app (W K i r)
        (1 : Γ(E K i,W K i r)) =
        p (↑w⁻¹ : Γ(S K,V K i r)) • ambientCompatibleFrameSection B (W K i r) frame :=
    original_coble_actual_Ei_cubic_tensor_frame_on_smaller_old_open K i F.c
      (originalCobleOldCubicFrameNeighbourhood K i F.c) F.a F.ha F.cubicFrame F.cubic_inclusion
      F.F (V K i r) (hOld.trans inf_le_left) (hP K i r hT) eJ eG
      a₀ b₀ g hRes.2 hC hJ' hG' hRes.1
  exact EPI.ActualMappedInverseUnitFrameValue.mapped_inverse_unit_frame_value_of_same_included_value p (a₀*c₀^2) bu
    (original_coble_actual_Ei_physical_normal_local_product_unit_value K i F.c r hT hOld) _ _ hCube

end EPIPaperISexticProj.E0AlgebraicSpecialization
