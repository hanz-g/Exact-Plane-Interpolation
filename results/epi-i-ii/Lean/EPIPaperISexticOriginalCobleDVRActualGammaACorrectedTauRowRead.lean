import EPIPaperISexticOriginalCobleDVRSecondActualEveryNativeRowAffineRead
import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteCentralPair
import EPIPaperISexticOriginalCobleDVRSecondGlobalNativeFirstCoefficient
import EPIPaperISexticOriginalCobleDVRSecondGlobalNativePrincipalRange
import EPIPaperISexticOriginalCobleDVRSecondActualOldAmbientPrincipalAtlas

/-! Identify the normalized native τ/(corrected g) row generator
with that SAME actual w from the twenty-branch geometry; its
companion exceptional generator is the literal pulled Q.s.val.
No unit is left in the ambient τ-product normalization. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules BiranII
open EPIPaperI.CobleSecondBlowupChart EPI.ActualAffineOpenSpecRingRead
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
private abbrev T (A : D K) (Q : Q₀ K A) : (X K).affineOpens := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K) (pair K A Q)
private abbrev g (A : D K) (Q : Q₀ K A) := originalCobleDVRSecondGlobalDegreeOneArrow K (v K) (U K A) Q.s
private abbrev p := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev E (A : D K) (Q : Q₀ K A) := originalCobleDVRSecondActualEveryNativeRowRead K (v K) (U K A) Q.s
private abbrev G (A : D K) (Q : Q₀ K A) : Γ(X K,(T K A Q).val) := originalCobleDVRSecondActualEveryNativeRowExceptionalGenerator K (v K) (U K A) Q.s
private abbrev W (A : D K) (Q : Q₀ K A) : Γ(X K,(T K A Q).val) := originalCobleDVRSecondActualEveryNativeRowOldGenerator K (v K) (U K A) Q.s Q.t

theorem original_coble_actual_GammaA_corrected_tau_row_generators
    (A : D K) (Q : Q₀ K A)
    (w : Γ(X K,(T K A Q).val))
    (hRead : ∀ h : (⊤ : (Spec (B K A Q)).Opens)≤(g K A Q)⁻¹ᵁ (T K A Q).val,
      (Scheme.ΓSpecIso (B K A Q)).hom ((g K A Q).appLE (T K A Q).val ⊤ h w) =
        reesChartRatio (I K A) Q.s Q.t) :
    let h : (T K A Q).val≤p K ⁻¹ᵁ (U K A).val :=
      (originalCobleDVRSecondGlobalPrincipalOpen_is_degreeOne_range K (v K) (U K A) Q.s).ge.trans
        (original_Coble_second_principal_chart_over_actual_first_affine K (v K) (U K A) Q.s)
    w=W K A Q ∧ G K A Q=(p K).appLE (U K A).val (T K A Q).val h Q.s.val := by
  let hT : (T K A Q).val≤p K ⁻¹ᵁ (U K A).val :=
    (originalCobleDVRSecondGlobalPrincipalOpen_is_degreeOne_range K (v K) (U K A) Q.s).ge.trans
      (original_Coble_second_principal_chart_over_actual_first_affine K (v K) (U K A) Q.s)
  let _ : IsOpenImmersion (g K A Q) :=
    @IsOpenImmersion.comp _ _ _ (ambientNativeChartArrow (I K A) Q.s)
      (originalCobleDVRSecondGlobalReesChart K (v K) (U K A))
      (nativeAmbientChart_isOpenImmersion (I K A) Q.s)
      (originalCobleDVRSecondGlobalReesChart_isOpenImmersion K (v K) (U K A))
  let hG : (⊤ : (Spec (B K A Q)).Opens)≤(g K A Q)⁻¹ᵁ (T K A Q).val :=
    (g K A Q).preimage_opensRange.ge
  constructor
  · apply (E K A Q).injective
    exact (hRead hG).trans ((E K A Q).apply_symm_apply (reesChartRatio (I K A) Q.s Q.t)).symm
  · apply (E K A Q).injective
    let hP : (⊤ : (Spec (B K A Q)).Opens)≤(g K A Q≫p K)⁻¹ᵁ (U K A).val :=
      hG.trans ((g K A Q).preimage_mono hT)
    have hComp := ConcreteCategory.congr_hom
      (Scheme.Hom.appLE_comp_appLE (g K A Q) (p K) (U K A).val (T K A Q).val ⊤ hT hG) Q.s.val
    have hN := originalCobleDVRSecondGlobalDegreeOne_first_affine_coefficient K (v K) (U K A) Q.s hP Q.s.val
    exact ((E K A Q).apply_symm_apply (algebraMap Γ(F K,(U K A).val) (actualReesChart (I K A) Q.s) Q.s.val)).trans
      (((congrArg (Scheme.ΓSpecIso (B K A Q)).hom hComp).trans hN).symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
