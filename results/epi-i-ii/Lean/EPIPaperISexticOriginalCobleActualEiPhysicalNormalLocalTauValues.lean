import EPIPaperISexticOriginalCobleActualEiPhysicalNormalLocalOperands

/-! The actual local τ and old Γ included values, using the checked
native G.oldEquation trace. No cubic data or normal-map term. -/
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

theorem original_coble_actual_Ei_physical_normal_local_tau_values
    (G : OriginalCobleActualEulerPhysicalCommonData K) (i : Fin 10)
    (r : C K i) (hT : r.A.val≤(T K).val)
    (hw : r.oldEquation=(S₂ K).presheaf.map (homOfLE hT).op G.oldEquation) :
    let a := originalCobleActualEiPrescribedTauExceptionalFrame K (A₀ K) (Q K) i r hT
    let b := originalCobleActualEiPrescribedTauOldFrame K (A₀ K) (Q K) i r hT
    let c := originalCobleActualEiPrescribedTauGammaFrame K (A₀ K) (Q K) i r hT
    let x : Γ(S₂ K,r.A.val) := (W₀ K).sheafι.app r.A.val
      (ambientCompatibleFrameSection (W₀ K).sheaf r.A.val a)
    let y : Γ(S₂ K,r.A.val) := (N K).sheafι.app r.A.val
      (ambientCompatibleFrameSection (N K).sheaf r.A.val b)
    x*y=(S₂ K).presheaf.map r.A.val.leTop.op (originalCobleDVRSecondGlobalParameter K (v K)) ∧
      y=r.oldEquation ∧
      x=(π K).appLE (U K).val r.A.val (hR K i r hT) (Q K).s.val ∧
      (G₀ K).sheafι.app (V K i r)
        (ambientCompatibleFrameSection (G₀ K).sheaf (V K i r) c)=(j K).app r.A.val x :=
  original_coble_actual_Ei_prescribed_tau_frame_values K (A₀ K) (Q K) G.oldEquation
    (original_coble_actual_Ei_physical_normal_old_read K G) i r hT hw

theorem original_coble_actual_Ei_physical_normal_local_gamma_frame_value
    (G : OriginalCobleActualEulerPhysicalCommonData K) (i : Fin 10)
    (r : C K i) (hT : r.A.val≤(T K).val)
    (hw : r.oldEquation=(S₂ K).presheaf.map (homOfLE hT).op G.oldEquation) :
    let c := originalCobleActualEiPrescribedTauGammaFrame K (A₀ K) (Q K) i r hT
    actualNativeIncludedIdealValue (G₀ K) (V K i r)
      (ambientCompatibleFrameSection (G₀ K).sheaf (V K i r) c) =
      (j K).app r.A.val ((π K).appLE (U K).val r.A.val (hR K i r hT) (Q K).s.val) := by
  have h := original_coble_actual_Ei_physical_normal_local_tau_values K G i r hT hw
  exact h.2.2.2.trans (congrArg ((j K).app r.A.val).hom h.2.2.1)

end EPIPaperISexticProj.E0AlgebraicSpecialization
