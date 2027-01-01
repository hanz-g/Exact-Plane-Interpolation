import EPIPaperISexticOriginalCobleWCanonicalGammaAFiniteRawHomScalarCoefficient
import EPIPaperISexticOriginalCobleWActualFiniteCommonOpenCalibratedFieldValue
import EPIPaperISexticOriginalCobleWCanonicalActualFramedPolynomialCells

/-! Expose the same actual native calibrated section and its field read before the localized raw
Hom ratio. Use variable x,hx,hu,e on the actual original W finite chart, and arbitrary genuine
affine refinement gV; there is no cofinal total chart R, no marked FC record and no fixed G
specialization. The exact calibrated coefficient is the actual identity, and its field value is
the strict finite common-open physical value. -/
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

theorem original_Coble_W_canonical_finite_native_calibrated_open_field_packet
    (d t : ℕ) (x : F₀ K) (hx : x ∈ (U K).val) (hu : IsRegular (u K))
    (e : C₀ K ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K = originalCobleGammaConormalAChart K)
    (D : H K) (a : K) (hD : branchPointEval K a D≠0)
    (gV : Spec (CommRingCat.of (L K D)) ⟶ (D₀ K d x hx).physical.toScheme)
    (hAffine : gV≫(D₀ K d x hx).physical.ι=
      (Spec.map (CommRingCat.ofHom (algebraMap (H K) (L K D)))≫(P₀ K d t).affine.inv)≫(P₀ K d t).U.ι)
    (hU : (P₀ K d t).U≤(y K) ⁻¹ᵁ Z₀ K)
    (m : A K t ⟶ B₀ K d) :
    let V := (D₀ K d x hx).physical
    let P := P₀ K d t
    let hP : V≤P.U := (D₀ K d x hx).inCell
    let hV := (D₀ K d x hx).inNative
    ∃ κ : Γ(W K,V),
      IsUnit κ ∧
      (W K).presheaf.map (homOfLE hP).op
        (ambientNativeHomFrameCoefficient ((AW K).map m) P.U P.sourceFrame P.targetFrame) =
        (f K).appLE (T₁ K) V hV
          (ambientNativeHomFrameCoefficient m (T₁ K)
            (originalCobleActualSecondRawPhysicalSourceFrame K (A₀ K) hu (Q K).s t)
            (originalCobleActualSecondGammaAFiniteRawTargetFrame K d x hx))*κ ∧
      branchLocalPointEval K a D hD (actualRefinementCoefficient V gV κ)=
        originalCobleActualPlaneCutXzeroScalar K d*(a^2)^d := by
  let V := (D₀ K d x hx).physical
  let P := P₀ K d t
  let hP : V≤P.U := (D₀ K d x hx).inCell
  let hV := (D₀ K d x hx).inNative
  let hZ := original_Coble_actual_GammaA_binary_physical_open_le_Z K (A₀ K) e he
  let s := (Proj (grade K)).presheaf.map (homOfLE hZ).op (originalCobleGammaFormA_Z_section K)
  let hT' := hV.trans (original_Coble_actual_W_native_arm_over_GammaA_physical K (A₀ K) (Q K).s).2
  let ell := originalCobleActualPlaneCutXzeroScalar K d
  let κ : Γ(W K,V) := ((originalCobleSecondWToK K (v K)).appLE ⊤ V le_top
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ell))*((y K).appLE (V' K) V hT' (s^d))
  let cR := ambientNativeHomFrameCoefficient m (T₁ K)
    (originalCobleActualSecondRawPhysicalSourceFrame K (A₀ K) hu (Q K).s t)
    (originalCobleActualSecondGammaAFiniteRawTargetFrame K d x hx)
  let cP := ambientNativeHomFrameCoefficient ((AW K).map m) P.U P.sourceFrame P.targetFrame
  have hCal : (W K).presheaf.map (homOfLE hP).op cP=(f K).appLE (T₁ K) V hV cR*κ ∧ IsUnit κ :=
    original_Coble_W_canonical_GammaA_finite_raw_Hom_scalar_coefficient_and_unit K d t x hx hu e he m
  have hArrow : P.affine.inv≫P.U.ι=originalCobleDVRSecondActualEulerPolynomialCell K 1 0 :=
    original_Coble_W_canonical_actual_framed_polynomial_cell_arrow K d t p₀
  have hk : branchLocalPointEval K a D hD (actualRefinementCoefficient V gV κ)=ell*(a^2)^d :=
    original_coble_actual_W_finite_common_open_calibrated_field_value K P.U V hP P.affine hArrow D gV hAffine hU
      (V' K) hZ hT' ell a d hD
  exact ⟨κ,hCal.2,hCal.1,hk⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
