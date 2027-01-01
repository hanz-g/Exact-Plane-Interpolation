import EPIPaperISexticOriginalCobleDVRSecondWNormalizedPhysicalFrameIdentity
import EPIPaperISexticOriginalCobleDVRSecondWNormalizedRatioElementMatch
import AuditEPIPaperISexticOriginalCobleDVRSecondWNativeRatioSameAxisLiteral
import EPIActualNativeNormalizedProductBranchRefinement

/-! Same-axis local normalized frames glue on the actual physical
refinement: two original native rows equal modulo the same centre
square yield exact same target frame with the common actual ambient
frame. This remains true for independent raw ambient frames, and
does not rely on equality of their projective projections. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualHorizontalPullbackFrame EPI.ActualNativeProductFrameReplacement EPI.ActualAffineOpenPullbackCoefficient
open EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev V (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K v U t).val
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
private abbrev c := originalCobleDVRSecondCentralToGlobal K v
private abbrev w := originalCobleDVRSecondGlobalWToCentral K v
private abbrev f := originalCobleDVRSecondGlobalWToSecond K v
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev BW (d q : ℕ) := (pullback (w K v)).obj ((pullback (c K v)).obj (B K v d q))
private abbrev M (d q : ℕ) := originalCobleDVRSecondExtendingAmbient K v d q
private abbrev MW (d q : ℕ) := (pullback (w K v)).obj ((pullback (c K v)).obj (M K v d q))
private abbrev H (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K v U t s


private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion

set_option maxRecDepth 1600 in
theorem original_Coble_W_native_same_axis_physical_target_frames_equal
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) (d q : ℕ)
    (ht : H K v U t s ≤ V K v U t) (hs : H K v U t s ≤ V K v U s)
    (e₀ : O (V K v U t).toScheme ≅ (M K v d q).restrict (V K v U t).ι)
    (e₁ : O (V K v U s).toScheme ≅ (M K v d q).restrict (V K v U s).ι)
    (b₀ : OriginalCobleNativeExtendingProductSection K v U t d q e₀)
    (b₁ : OriginalCobleNativeExtendingProductSection K v U s d q e₁)
    (hRows : s.val-t.val ∈ (I K v U)^2)
    (S : (W K v).Opens) (l : S ≤ (f K v) ⁻¹ᵁ H K v U t s)
    (c' : O S.toScheme ≅ (MW K v d q).restrict S.ι) :
    originalCobleWNativeTargetFrameOnPhysicalOpen K v U s d q e₁ b₁ S
      (l.trans ((f K v).preimage_mono hs)) c' =
    originalCobleWNativeTargetFrameOnPhysicalOpen K v U t d q e₀ b₀ S
      (l.trans ((f K v).preimage_mono ht)) c' := by
  let D := originalCobleWNativeNormalizedOverlapDataSplit K v U t s d q ht hs e₀ e₁ b₀ b₁
  let ρ := ((W K v).homOfLE l).appTop
  have hMatch := original_Coble_W_normalized_overlap_ratio_is_fixed_native_element K v U t s
    d q ht hs e₀ e₁ b₀ b₁
  have hOne : ρ D.ratio = (1 : Γ(S.toScheme,⊤)) :=
    (congrArg ρ.hom hMatch).trans
      (literal_same_axis_original_W_ratio_restricts_to_one K v U t s hRows S l)
  have hD : D.upperRefinedFrame l c' = D.lowerRefinedFrame l c' := by
    apply Iso.ext
    simpa only [one_pow,globalSectionsSmul_one,Category.id_comp] using
      D.verticalRefinedTransition l c' 1 hOne
  obtain ⟨ha,hb⟩ := original_Coble_W_normalized_physical_frames_are_actual K v U t s d q ht hs e₀ e₁ b₀ b₁ S l c' c'
  exact hb.symm.trans (hD.trans ha)

end EPIPaperISexticProj.E0AlgebraicSpecialization
