import EPIPaperISexticOriginalCobleWCanonicalGammaAFiniteRawHomScalarCoefficient
import EPIPaperISexticOriginalCobleWActualFiniteCommonOpenCalibratedFieldValue
import EPIPaperISexticOriginalCobleWCanonicalActualFramedPolynomialCells
import EPIPaperISexticOriginalCobleWPolynomialAmbientHomCoefficient
import EPIActualRefinementCalibratedUnitRatio

/-! Exact calibrated unit between the literal finite W polynomial and
the restriction of the same total raw Hom on a genuine common affine
localization. Deliberately use arbitrary smaller total open R: the
actual E_i weighted frame will restrict to it in a separate thin step. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualAffineRefinementCoefficientNaturality EPI.ActualNativeAmbientHomCoefficientOverlap
open EPI.ActualOpenModuleFrame EPI.ActualAffineChartGlobalCoordinates
open EPIPaperI.CobleSecondBlowupChart EPIPaperI.CobleWBranchSeries EPIPaperI.CobleWeightedPowerSeriesReadback
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A₀ K)
private abbrev Y₀ := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev F₀ := originalCobleDVRFirstGlued K (v K)
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev y := originalCobleDVRSecondActualEulerBaseProjection K
private abbrev Z₀ := Proj.basicOpen (grade K) (coordZ K)
private abbrev T₁ := (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K) (Q K).s).val
private abbrev V' := originalCobleActualGammaABinaryPhysicalOpen K (A₀ K)
private abbrev C₀ := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K)
private abbrev j := originalCobleDVRSecondCenterAffineChart K (v K) (U K)
private abbrev f := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev u := originalCobleDVRActualGammaAFrameUnitSection K (A₀ K)
  (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
private abbrev B₀ (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K (v K)) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K (v K))
private abbrev p₀ : Cell.{u} := (⟨1⟩,⟨0⟩)
private abbrev P₀ (d t : ℕ) := originalCobleWCanonicalActualFramedPolynomialCell K d t p₀
private abbrev H := WChartRing K
private abbrev L (D : H K) := Localization.Away D
private abbrev D₀ (d : ℕ) (x : F₀ K) (hx : x ∈ (U K).val) :=
  originalCobleActualWCanonicalGammaAFinitePhysicalData K d x hx

theorem original_Coble_W_canonical_raw_Hom_localized_calibrated_ratio
    (d t : ℕ) (x : F₀ K) (hx : x ∈ (U K).val) (hu : IsRegular (u K))
    (e : C₀ K ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K = originalCobleGammaConormalAChart K)
    (R : (Y₀ K).Opens) (hR : R≤T₁ K)
    (D : H K) (a : K) (hD : branchPointEval K a D≠0)
    (gR : Spec (CommRingCat.of (L K D)) ⟶ R.toScheme)
    (gV : Spec (CommRingCat.of (L K D)) ⟶ (D₀ K d x hx).physical.toScheme)
    (hCommon : gR≫R.ι=(gV≫(D₀ K d x hx).physical.ι)≫f K)
    (hAffine : gV≫(D₀ K d x hx).physical.ι=
      (Spec.map (CommRingCat.ofHom (algebraMap (H K) (L K D)))≫(P₀ K d t).affine.inv)≫(P₀ K d t).U.ι)
    (hU : (P₀ K d t).U≤(y K) ⁻¹ᵁ Z₀ K)
    (m : A K t ⟶ B₀ K d) :
    ∃ b : (L K D)ˣ,
      actualRefinementCoefficient R gR
        ((Y₀ K).presheaf.map (homOfLE hR).op
          (ambientNativeHomFrameCoefficient m (T₁ K)
            (originalCobleActualSecondRawPhysicalSourceFrame K (A₀ K) hu (Q K).s t)
            (originalCobleActualSecondGammaAFiniteRawTargetFrame K d x hx))) =
        (↑b : L K D)*algebraMap (H K) (L K D)
          (originalCobleActualWPolynomialReadback K (v K) d t (P₀ K d t) ((AW K).map m)) ∧
      branchLocalPointEval K a D hD (↑b : L K D)=
        (originalCobleActualPlaneCutXzeroScalar K d*(a^2)^d)⁻¹ := by
  let V := (D₀ K d x hx).physical
  let P := P₀ K d t
  let hP : V≤P.U := (D₀ K d x hx).inCell
  let hV := (D₀ K d x hx).inNative
  let hZ := original_Coble_actual_GammaA_binary_physical_open_le_Z K (A₀ K) e he
  let s := (Proj (grade K)).presheaf.map (homOfLE hZ).op (originalCobleGammaFormA_Z_section K)
  let hT' := hV.trans (original_Coble_actual_W_native_arm_over_GammaA_physical K (A₀ K) (Q K).s).2
  let ell := originalCobleActualPlaneCutXzeroScalar K d
  let k : Γ(W K,V) := ((originalCobleSecondWToK K (v K)).appLE ⊤ V le_top
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ell))*((y K).appLE (V' K) V hT' (s^d))
  let cR := ambientNativeHomFrameCoefficient m (T₁ K)
    (originalCobleActualSecondRawPhysicalSourceFrame K (A₀ K) hu (Q K).s t)
    (originalCobleActualSecondGammaAFiniteRawTargetFrame K d x hx)
  let cP := ambientNativeHomFrameCoefficient ((AW K).map m) P.U P.sourceFrame P.targetFrame
  let ε := branchLocalPointEval K a D hD
  let ρ := algebraMap (H K) (L K D)
  have hCal : (W K).presheaf.map (homOfLE hP).op cP=(f K).appLE (T₁ K) V hV cR*k ∧ IsUnit k :=
    original_Coble_W_canonical_GammaA_finite_raw_Hom_scalar_coefficient_and_unit K d t x hx hu e he m
  have hArrow : P.affine.inv≫P.U.ι=originalCobleDVRSecondActualEulerPolynomialCell K 1 0 :=
    original_Coble_W_canonical_actual_framed_polynomial_cell_arrow K d t p₀
  have hk : ε (actualRefinementCoefficient V gV k)=ell*(a^2)^d :=
    original_coble_actual_W_finite_common_open_calibrated_field_value K P.U V hP P.affine hArrow D gV hAffine hU
      (V' K) hZ hT' ell a d hD
  obtain ⟨b,hb,hEval⟩ := actual_refined_common_open_calibrated_unit_ratio (f K) (T₁ K) R hR
    P.U V hP hV gR gV hCommon P.affine ρ hAffine cR cP k hCal.2 hCal.1 ε
  have hPoly : originalCobleActualWPolynomialReadback K (v K) d t P ((AW K).map m) =
      actualRefinementCoefficient P.U P.affine.inv cP :=
    original_Coble_actual_W_polynomial_readback_of_ambient_Hom_coefficient K (v K) d t P ((AW K).map m)
  exact ⟨b,hb.trans (congrArg ((↑b : L K D)*·) (congrArg ρ hPoly.symm)),hEval.trans (congrArg (·⁻¹) hk)⟩
end EPIPaperISexticProj.E0AlgebraicSpecialization
