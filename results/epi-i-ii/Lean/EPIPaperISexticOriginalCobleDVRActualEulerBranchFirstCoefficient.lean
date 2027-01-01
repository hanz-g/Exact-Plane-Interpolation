import EPIPaperISexticOriginalCobleDVRActualEulerBranchAmbientSectionReadback
import EPIPaperISexticOriginalCobleDVRActualGammaACorrectedRadiusFirstPullback
import EPIPaperISexticOriginalCobleActualEulerBranchPoint
import EPIPaperISexticOriginalCobleOrderedContactAlphaCoefficient

/-! On the exact physical corrected-g branch arrow, every actual
first section has its original Γ_A quotient followed by the native
branch-base map. In particular the actual α evaluates to a^12,
not an independently normalized field unit. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules BiranII
open EPIPaperI.CobleSecondBlowupChart EPI.ActualSpecOpenFactorCoefficient
open scoped AlgebraicGeometry Polynomial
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
private abbrev C (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev pair (A : D K) (Q : Q₀ K A) := originalCobleDVRActualGammaAFiniteCentralPair K A Q
private abbrev T (A : D K) (Q : Q₀ K A) := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K) (pair K A Q)
private abbrev b (A : D K) (Q : Q₀ K A) := originalCobleDVRSecondGlobalDegreeOneArrow K (v K) (U K A) Q.s
private abbrev p := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev j (A : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
private abbrev L (i : ActualE0BranchIndex) := originalCobleActualEulerBranchLocalRing K i
private abbrev g (A : D K) (Q : Q₀ K A) (e : C K A ≃+* SrcA K) (i : ActualE0BranchIndex) :=
  originalCobleDVRActualEulerBranchAmbientOpenArrow K A Q e i
private abbrev α (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A A.α

theorem original_coble_actual_Euler_branch_first_coefficient
    (A : D K) (Q : Q₀ K A) (e : C K A ≃+* SrcA K) (i : ActualE0BranchIndex)
    (s : Γ(F K,(U K A).val)) :
    let hT := original_Coble_actual_GammaA_corrected_g_over_first_open K A Q
    originalCobleDVRActualEulerBranchAmbientSectionMap K A Q e i
      ((p K).appLE (U K A).val (T K A Q).val hT s) =
      originalCobleActualEulerBranchBaseMap K i (e (Ideal.Quotient.mk (I K A) s)) := by
  let k := CommRingCat.ofHom (originalCobleDVRActualEulerBranchAmbientRingMap K A Q e i)
  let _ : IsOpenImmersion (b K A Q) :=
    originalCobleDVRSecondAmbientPairChart_isOpenImmersion K (v K) (Sum.inr (pair K A Q,true))
  let hTop : (⊤ : (Spec (B K A Q)).Opens)≤(b K A Q)⁻¹ᵁ (T K A Q).val :=
    (b K A Q).preimage_opensRange.ge
  let hT := original_Coble_actual_GammaA_corrected_g_over_first_open K A Q
  let hP : (⊤ : (Spec (B K A Q)).Opens)≤(b K A Q≫p K)⁻¹ᵁ (U K A).val :=
    hTop.trans ((b K A Q).preimage_mono hT)
  let x : Γ(X K,(T K A Q).val) := (p K).appLE (U K A).val (T K A Q).val hT s
  have hMap : originalCobleDVRActualEulerBranchAmbientSectionMap K A Q e i x =
      k ((Scheme.ΓSpecIso (B K A Q)).hom ((b K A Q).appLE (T K A Q).val ⊤ hTop x)) :=
    actual_Spec_open_factor_coefficient (T K A Q).val (b K A Q) k (g K A Q e i) hTop
      (originalCobleDVRActualEulerBranchAmbientOpenArrow_native K A Q e i) x
  have hComp := ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_comp_appLE (b K A Q) (p K) (U K A).val (T K A Q).val ⊤ hT hTop) s
  have hS := originalCobleDVRSecondGlobalDegreeOne_first_affine_coefficient K (v K) (U K A) Q.s hP s
  have hK := originalCobleDVRActualEulerBranchNativeRingMap_base K A Q e i (Ideal.Quotient.mk (I K A) s)
  exact hMap.trans ((congrArg k.hom ((congrArg (Scheme.ΓSpecIso (B K A Q)).hom hComp).trans hS)).trans hK)

theorem original_coble_actual_Euler_branch_first_alpha_value
    (A : D K) (Q : Q₀ K A) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K A=originalCobleGammaConormalAChart K)
    (i : ActualE0BranchIndex) :
    let hT := original_Coble_actual_GammaA_corrected_g_over_first_open K A Q
    originalCobleActualEulerBranchPointRead K i
      (originalCobleDVRActualEulerBranchAmbientSectionMap K A Q e i
        ((p K).appLE (U K A).val (T K A Q).val hT (α K A))) =
      (originalCobleEulerAllBranchParameter K i)^12 := by
  let E := originalCobleActualEulerBranchPointRead K i
  have hα := original_coble_actual_ordered_contact_alpha_coefficient K A e
    (originalCobleDVRActualGammaAFrameCoeff_actual_section K A e he) i
  exact (congrArg E (original_coble_actual_Euler_branch_first_coefficient K A Q e i (α K A))).trans
    ((RingHom.congr_fun (originalCobleActualEulerBranchPointRead_original_base K i) _).trans hα)

end EPIPaperISexticProj.E0AlgebraicSpecialization
