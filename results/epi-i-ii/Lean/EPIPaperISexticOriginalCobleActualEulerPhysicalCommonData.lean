import EPIPaperISexticOriginalCobleDVRSecondActualEulerProduct
import EPIPaperISexticOriginalCobleDVRActualEulerBranchAmbientOnePairAllBranches
import EPIPaperISexticOriginalCobleDVRActualEulerBranchAmbientContactMembership
import EPIPaperISexticOriginalCobleDVRActualGammaAFirstPhysicalProductFrame
import EPIPaperISexticOriginalCobleDVRActualGammaACofinalFirstRadius

/-! Fix the single actual physical corrected Γ_A chart, its actual
coefficient isomorphism, one actual point of the same first affine,
and one literal pair u,w with native readback simultaneously for all
twenty original contacts. This common data precedes all weights. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A₀ K)
private abbrev F := originalCobleDVRFirstGlued K (v K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev C₀ := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K)
private abbrev j₀ := originalCobleDVRSecondCenterAffineChart K (v K) (U K)
private abbrev T := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K)
  (originalCobleDVRActualGammaAFiniteCentralPair K (A₀ K) (Q K))
private abbrev J := originalCobleDVRSecondPulledFirstExceptionalIdeal K (v K)
private abbrev V := originalCobleDVRSecondActualOldAmbientIdeal K (v K)
private abbrev π := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev u := originalCobleDVRActualGammaAFrameUnitSection K (A₀ K) (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev I := (originalCobleDVRSecondCenter K (v K)).ideal (U K)
private abbrev R₀ := CommRingCat.of (actualReesChart (I K) (Q K).s)
private abbrev g₀ := originalCobleDVRSecondGlobalDegreeOneArrow K (v K) (U K) (Q K).s

structure OriginalCobleActualEulerPhysicalCommonData where
  e : C₀ K ≃+* SrcA K
  he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j₀ K=originalCobleGammaConormalAChart K
  x : F K
  hx : x∈(U K).val
  hu : IsRegular (u K)
  radius : Γ(Y K,(T K).val)
  oldEquation : Γ(Y K,(T K).val)
  radius_ideal : (J K).ideal (T K)=Ideal.span {radius}
  old_ideal : (V K).ideal (T K)=Ideal.span {oldEquation}
  old_regular : IsRegular oldEquation
  native_read :
    ∀ h : (⊤ : (Spec (R₀ K)).Opens)≤(g₀ K)⁻¹ᵁ (T K).val,
      (Scheme.ΓSpecIso (R₀ K)).hom ((g₀ K).appLE (T K).val ⊤ h radius) =
        algebraMap Γ(F K,(U K).val) (actualReesChart (I K) (Q K).s) (u K) ∧
      (Scheme.ΓSpecIso (R₀ K)).hom ((g₀ K).appLE (T K).val ⊤ h oldEquation) =
        reesChartRatio (I K) (Q K).s (Q K).t

theorem exists_original_coble_actual_Euler_physical_common_data :
    Nonempty (OriginalCobleActualEulerPhysicalCommonData K) := by
  obtain ⟨e,_,he⟩ := originalCobleDVRActualGammaAFrameUnitSection_original_coefficient_iso K (A₀ K)
  obtain ⟨u₂,w,hJ,hV,hw,hRead,_⟩ :=
    originalCobleDVRActualEulerBranchAmbientSectionMap_one_pair_all_branches K (A₀ K) (Q K)
  let z : Spec (CommRingCat.of K) := ⟨⊥,Ideal.isPrime_bot⟩
  let y := originalCobleGammaAOrderedContactToExceptional K (false,originalCobleFinTenOrder 0) z
  let t := originalCobleActualEiToSecond K (v K) 0 y
  have ht : t∈(T K).val :=
    originalCobleDVRActualEulerBranchAmbientContact_mem_corrected_open K (A₀ K) (Q K) e false 0 he z
  have hx : (π K) t∈(U K).val :=
    (Scheme.Hom.mem_preimage (π K)).mp (original_Coble_actual_GammaA_corrected_g_over_first_open K (A₀ K) (Q K) ht)
  exact ⟨⟨e,he,(π K) t,hx,original_coble_actual_GammaA_first_radius_is_regular K (A₀ K),
    u₂,w,hJ,hV,hw,hRead⟩⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
