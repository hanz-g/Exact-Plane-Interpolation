import EPIPaperISexticOriginalCobleDVRActualGammaACorrectedRadiusFirstPullback
import EPIPaperISexticOriginalCobleDVRSecondEiWeightedNativeCoefficientFrame

/-! On every genuine smaller weighted affine of the corrected
g-chart, the same prescribed radius restricts to the first pulled
radius. This is an equality in the actual section ring, before
closed restriction or any residue-field evaluation. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev F := originalCobleDVRFirstGlued K (v K)
private abbrev X := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev Q₀ (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev I (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev B (A : D K) (Q : Q₀ K A) := CommRingCat.of (actualReesChart (I K A) Q.s)
private abbrev pair (A : D K) (Q : Q₀ K A) := originalCobleDVRActualGammaAFiniteCentralPair K A Q
private abbrev T (A : D K) (Q : Q₀ K A) := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K) (pair K A Q)
private abbrev g (A : D K) (Q : Q₀ K A) := originalCobleDVRSecondGlobalDegreeOneArrow K (v K) (U K A) Q.s
private abbrev p := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev u (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A (originalCobleDVRActualGammaAFrameNativeRadius K)

theorem original_coble_actual_GammaA_cofinal_radius_is_first_pullback
    (A : D K) (Q : Q₀ K A) (u₂ : Γ(X K,(T K A Q).val))
    (hRead : ∀ h : (⊤ : (Spec (B K A Q)).Opens)≤(g K A Q)⁻¹ᵁ (T K A Q).val,
      (Scheme.ΓSpecIso (B K A Q)).hom ((g K A Q).appLE (T K A Q).val ⊤ h u₂) =
        algebraMap Γ(F K,(U K A).val) (actualReesChart (I K A) Q.s) (u K A))
    (i : Fin 10) (r : OriginalCobleActualEiWeightedChart K (v K) i)
    (hT : r.A.val≤(T K A Q).val)
    (hr : r.radius = (X K).presheaf.map (homOfLE hT).op u₂) :
    r.radius = (p K).appLE (U K A).val r.A.val
      (hT.trans (original_Coble_actual_GammaA_corrected_g_over_first_open K A Q)) (u K A) := by
  let hV := original_Coble_actual_GammaA_corrected_g_over_first_open K A Q
  have h₀ := original_Coble_actual_GammaA_corrected_radius_is_first_pullback K A Q u₂ hRead
  have h₁ := ConcreteCategory.congr_hom ((p K).appLE_map hV (homOfLE hT).op) (u K A)
  exact hr.trans ((congrArg ((X K).presheaf.map (homOfLE hT).op).hom h₀).trans h₁)

end EPIPaperISexticProj.E0AlgebraicSpecialization
