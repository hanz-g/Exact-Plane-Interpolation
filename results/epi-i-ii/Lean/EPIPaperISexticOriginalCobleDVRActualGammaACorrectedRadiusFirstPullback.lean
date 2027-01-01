import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteCentralPair
import EPIPaperISexticOriginalCobleDVRSecondActualOldAmbientPrincipalAtlas
import EPIPaperISexticOriginalCobleDVRSecondGlobalNativeFirstCoefficient
import EPIPaperISexticOriginalCobleDVRSecondGlobalNativePrincipalRange

/-! The exact radial native readback of the one same physical pair
identifies its radius with the actual first-family section pulled
to the corrected second g chart. This is the scalar needed to
compare the raw J^t source to the same J₂^t generator. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart EPI.ActualAffineOpenSpecRingRead
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev F := originalCobleDVRFirstGlued K (v K)
private abbrev X := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev Q₀ (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev I (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev B (A : D K) (Q : Q₀ K A) := CommRingCat.of (actualReesChart (I K A) Q.s)
private abbrev pair (A : D K) (Q : Q₀ K A) := originalCobleDVRActualGammaAFiniteCentralPair K A Q
private abbrev T (A : D K) (Q : Q₀ K A) := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K) (pair K A Q)
private abbrev g (A : D K) (Q : Q₀ K A) := originalCobleDVRSecondGlobalDegreeOneArrow K (v K) (U K A) Q.s
private abbrev p := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev u (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A (originalCobleDVRActualGammaAFrameNativeRadius K)

theorem original_Coble_actual_GammaA_corrected_g_over_first_open
    (A : D K) (Q : Q₀ K A) : (T K A Q).val ≤ p K ⁻¹ᵁ (U K A).val :=
  (originalCobleDVRSecondGlobalPrincipalOpen_is_degreeOne_range K (v K) (U K A) Q.s).ge.trans
    (original_Coble_second_principal_chart_over_actual_first_affine K (v K) (U K A) Q.s)

theorem original_Coble_actual_GammaA_corrected_radius_is_first_pullback
    (A : D K) (Q : Q₀ K A) (u₂ : Γ(X K,(T K A Q).val))
    (hRead : ∀ h : (⊤ : (Spec (B K A Q)).Opens)≤(g K A Q)⁻¹ᵁ (T K A Q).val,
      (Scheme.ΓSpecIso (B K A Q)).hom ((g K A Q).appLE (T K A Q).val ⊤ h u₂) =
        algebraMap Γ(F K,(U K A).val) (actualReesChart (I K A) Q.s) (u K A)) :
    u₂ = (p K).appLE (U K A).val (T K A Q).val
      (original_Coble_actual_GammaA_corrected_g_over_first_open K A Q) (u K A) := by
  let _ : IsOpenImmersion (g K A Q) :=
    originalCobleDVRSecondAmbientPairChart_isOpenImmersion K (v K) (Sum.inr (pair K A Q,true))
  let hT := original_Coble_actual_GammaA_corrected_g_over_first_open K A Q
  let hG : (⊤ : (Spec (B K A Q)).Opens)≤(g K A Q)⁻¹ᵁ (T K A Q).val := (g K A Q).preimage_opensRange.ge
  let e := actualAffineOpenSpecRead (g K A Q) (T K A Q).val rfl hG
  have hP : (⊤ : (Spec (B K A Q)).Opens)≤(g K A Q≫p K)⁻¹ᵁ (U K A).val :=
    hG.trans ((g K A Q).preimage_mono hT)
  have hComp := ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_comp_appLE (g K A Q) (p K) (U K A).val (T K A Q).val ⊤ hT hG)
    (u K A)
  have hNative := originalCobleDVRSecondGlobalDegreeOne_first_affine_coefficient K (v K) (U K A) Q.s hP (u K A)
  apply e.injective
  change (Scheme.ΓSpecIso (B K A Q)).hom ((g K A Q).appLE (T K A Q).val ⊤ hG u₂) =
    (Scheme.ΓSpecIso (B K A Q)).hom ((g K A Q).appLE (T K A Q).val ⊤ hG ((p K).appLE (U K A).val (T K A Q).val hT (u K A)))
  exact (hRead hG).trans (((congrArg (Scheme.ΓSpecIso (B K A Q)).hom hComp).trans hNative).symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
