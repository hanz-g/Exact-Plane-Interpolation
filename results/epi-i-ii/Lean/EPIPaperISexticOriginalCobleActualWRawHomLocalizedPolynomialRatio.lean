import EPIPaperISexticOriginalCobleWPolynomialAmbientHomCoefficient
import EPIPaperISexticOriginalCobleDVRSecondEiCommonWChartCoefficient
import EPIPaperICobleWeightedCommonBranchTopCoefficient
import EPIActualRefinementCalibratedUnitRatio

/-! Exact localized raw Hom-to-polynomial ratio on arbitrary actual native W frame P₀, raw
ambient U, and common V. The physical scalar is the same native section κ on V, not a new chosen
field factor. Thus the coefficient/unit and finite actual field read can be consumed in
variables, before any chosen canonical G/FC contact specialization. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualAffineRefinementCoefficientNaturality EPI.ActualNativeAmbientHomCoefficientOverlap
open EPI.ActualAffineChartGlobalCoordinates
open EPIPaperI.CobleWBranchSeries EPIPaperI.CobleWeightedPowerSeriesReadback
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev S₂ := OriginalCobleDVRSecondGlobalRees K v
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev f := originalCobleDVRSecondGlobalWToSecond K v
private abbrev H := WChartRing K
private abbrev L (D : H K) := Localization.Away D
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K v d (d/6)
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K v) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K v)
private abbrev P (d t : ℕ) := OriginalCobleActualWPolynomialFrameChart K v d t
private abbrev O (X : Scheme.{u}) := SheafOfModules.unit X.ringCatSheaf

theorem original_coble_actual_W_raw_Hom_localized_polynomial_ratio_of_calibrated_open
    (d t : ℕ) (P₀ : P K v d t)
    (U R : (S₂ K v).Opens) (hR : R≤U)
    (V : (W K v).Opens) (hP : V≤P₀.U) (hV : V≤f K v ⁻¹ᵁ U)
    (af : O U.toScheme ≅ (A K v t).restrict U.ι)
    (bf : O U.toScheme ≅ (B K v d).restrict U.ι)
    (D : H K) (a h : K) (hD : branchPointEval K a D≠0)
    (gR : Spec (CommRingCat.of (L K D)) ⟶ R.toScheme)
    (gV : Spec (CommRingCat.of (L K D)) ⟶ V.toScheme)
    (hCommon : gR≫R.ι=(gV≫V.ι)≫f K v)
    (hAffine : gV≫V.ι=
      (Spec.map (CommRingCat.ofHom (algebraMap (H K) (L K D)))≫P₀.affine.inv)≫P₀.U.ι)
    (m : A K v t ⟶ B K v d)
    (κ : Γ(W K v,V)) (hκ : IsUnit κ)
    (hCal : (W K v).presheaf.map (homOfLE hP).op
      (ambientNativeHomFrameCoefficient ((AW K v).map m) P₀.U P₀.sourceFrame P₀.targetFrame) =
      (f K v).appLE U V hV (ambientNativeHomFrameCoefficient m U af bf)*κ)
    (hEval : branchLocalPointEval K a D hD (actualRefinementCoefficient V gV κ)=h) :
    ∃ b : (L K D)ˣ,
      actualRefinementCoefficient R gR
        ((S₂ K v).presheaf.map (homOfLE hR).op (ambientNativeHomFrameCoefficient m U af bf)) =
      (↑b : L K D)*algebraMap (H K) (L K D)
        (originalCobleActualWPolynomialReadback K v d t P₀ ((AW K v).map m)) ∧
      branchLocalPointEval K a D hD (↑b : L K D)=h⁻¹ := by
  let cR := ambientNativeHomFrameCoefficient m U af bf
  let cP := ambientNativeHomFrameCoefficient ((AW K v).map m) P₀.U P₀.sourceFrame P₀.targetFrame
  let ε := branchLocalPointEval K a D hD
  let ρ := algebraMap (H K) (L K D)
  obtain ⟨b,hb,hVal⟩ := actual_refined_common_open_calibrated_unit_ratio
    (f K v) U R hR P₀.U V hP hV gR gV hCommon P₀.affine ρ hAffine cR cP κ hκ hCal ε
  have hPoly : originalCobleActualWPolynomialReadback K v d t P₀ ((AW K v).map m) =
      actualRefinementCoefficient P₀.U P₀.affine.inv cP :=
    original_Coble_actual_W_polynomial_readback_of_ambient_Hom_coefficient K v d t P₀ ((AW K v).map m)
  exact ⟨b,hb.trans (congrArg ((↑b : L K D)*·) (congrArg ρ hPoly.symm)),
    hVal.trans (congrArg (·⁻¹) hEval)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
