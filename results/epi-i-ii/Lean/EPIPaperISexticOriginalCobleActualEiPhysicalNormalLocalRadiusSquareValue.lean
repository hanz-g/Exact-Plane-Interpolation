import EPIPaperISexticOriginalCobleActualEiPhysicalNormalLocalOperands

/-! The actual square-radius generator frame and its included value.
Only the true old affine regular radius and checked native G.radius
trace occur; no cubic tensor or global normal isomorphism. -/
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

def originalCobleActualEiPhysicalNormalLocalRadiusSquareFrame
    (i : Fin 10) (r : C K i)
    (hAff : IsAffineOpen (V K i r))
    (hReg : IsRegular ((j K).app r.A.val r.radius))
    (hJ : (J K).ideal (⟨V K i r,hAff⟩ : (S K).affineOpens)=
      Ideal.span {((j K).app r.A.val r.radius)}) : O (V K i r).toScheme ≅ ((J K)^2).sheaf.restrict (V K i r).ι :=
  actualNativeIdealPowerGeneratorFrame (J K)
    (⟨V K i r,hAff⟩ : (S K).affineOpens) ((j K).app r.A.val r.radius) hReg hJ 2

theorem original_coble_actual_Ei_physical_normal_local_radius_square_value
    (G : OriginalCobleActualEulerPhysicalCommonData K) (i : Fin 10)
    (r : C K i) (hT : r.A.val≤(T K).val)
    (hr : r.radius=(S₂ K).presheaf.map (homOfLE hT).op G.radius)
    (hAff : IsAffineOpen (V K i r))
    (hReg : IsRegular ((j K).app r.A.val r.radius))
    (hJ : (J K).ideal (⟨V K i r,hAff⟩ : (S K).affineOpens)=
      Ideal.span {((j K).app r.A.val r.radius)}) :
    let eJ := originalCobleActualEiPhysicalNormalLocalRadiusSquareFrame K i r hAff hReg hJ
    actualNativeIncludedIdealValue ((J K)^2) (V K i r)
      (ambientCompatibleFrameSection ((J K)^2).sheaf (V K i r) eJ) =
      ((j K).app r.A.val ((π K).appLE (U K).val r.A.val (hR K i r hT) (u₀ K)))^2 := by
  have hr' := original_coble_actual_Ei_physical_normal_radius_trace K G i r hT hr
  exact (actual_native_ideal_power_generator_frame_included_value (J K)
      (⟨V K i r,hAff⟩ : (S K).affineOpens) ((j K).app r.A.val r.radius) hReg hJ 2).trans
    (congrArg (fun x : Γ(S₂ K,r.A.val) => ((j K).app r.A.val x)^2) hr')

end EPIPaperISexticProj.E0AlgebraicSpecialization
