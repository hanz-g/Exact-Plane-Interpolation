import EPIPaperISexticOriginalCobleActualEiNativePointwisePairCalibration
import EPIPaperISexticOriginalCobleActualEiNativeOriginalPointwiseScalarLiteral
import EPIPaperISexticOriginalCobleActualEiChosenSingleContactTopWithDenominatorRawLocalFactorLiteral
import EPIPaperISexticOriginalCobleActualEiIntrinsicPairCalibrationFromNativeTracesLiteral
import EPIPaperISexticOriginalCobleActualEiIntrinsicPhysicalContactTargetNormalPackLiteral

/-! Independent literal full native pointwise pair calibration:
    same supplied actual contact bundle and hV, independently checked
    original scalar and paired actual literal proofs. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry BiranII
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame
open EPI.ActualNativeRegularProductPullback EPI.ActualNativeLaurentChartReadback
open EPI.ActualOpenDualFrame EPI.ActualFieldPointRestrictScalar
open EPIPaperI.CobleWBranchSeries EPIPaperI.CobleSecondBlowupChart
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
private abbrev T := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K)
  (originalCobleDVRActualGammaAFiniteCentralPair K (A₀ K) (Q K))
private abbrev T₁ := (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K) (Q K).s).val
private abbrev hT₁ : (T K).val≤T₁ K :=
  (originalCobleDVRSecondGlobalPrincipalOpen_is_degreeOne_range K (v K) (U K) (Q K).s).ge
private abbrev S₂ := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K (v K) i
private abbrev j := originalCobleDVRSecondActualOldAmbientInclusion K (v K)
private abbrev π := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev J := originalCobleDVRSecondPulledFirstExceptionalIdeal K (v K)
private abbrev AS (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
private abbrev BS (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
private abbrev AW := Scheme.Modules.pullback (originalCobleDVRSecondCentralToGlobal K (v K)) ⋙
  Scheme.Modules.pullback (originalCobleDVRSecondGlobalWToCentral K (v K))
private abbrev pCell : Cell.{u} := (⟨1⟩,⟨0⟩)
private abbrev P₀ (d t : ℕ) := originalCobleWCanonicalActualFramedPolynomialCell K d t pCell
private abbrev C (i : Fin 10) (d t : ℕ) (b : Bool) :=
  originalCobleActualEulerPrescribedContactRefinement K d t (P₀ K d t) b i
private abbrev idx (b : Bool) (i : Fin 10) : ActualE0BranchIndex := (b,originalCobleFinTenOrder i)
private abbrev a (b : Bool) (i : Fin 10) := originalCobleEulerAllBranchParameter K (idx b i)
private abbrev pt (b : Bool) (i : Fin 10) := originalCobleGammaAOrderedContactToExceptional K (idx b i)
private abbrev H (b : Bool) (i : Fin 10) := paramPolynomial (RingHom.id K) (a K b i) (formA K)
private abbrev CValue {i : Fin 10} (F : OriginalCobleEiPhysicalCubicCalibrationData K (v K) i) (b : Bool) :=
  F.κ*(originalCobleCubicOtherBranchProduct K (originalCobleFinTenOrder i)).eval (a K b i)/(H K b i)^3
private abbrev V (i : Fin 10) (d t : ℕ) (r : ∀ b, C K i d t b) (b : Bool) :=
  f K i ⁻¹ᵁ (r b).r.chart.A.val
private abbrev ell (d : ℕ) := originalCobleActualPlaneCutXzeroScalar K d

private abbrev C₀ := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K)
private abbrev j₀ := originalCobleDVRSecondCenterAffineChart K (v K) (U K)
private abbrev Ffirst := originalCobleDVRFirstGlued K (v K)
private abbrev Videal := originalCobleDVRSecondActualOldAmbientIdeal K (v K)
private abbrev u := originalCobleDVRActualGammaAFrameUnitSection K (A₀ K)
  (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev I := (originalCobleDVRSecondCenter K (v K)).ideal (U K)
private abbrev R₀ := CommRingCat.of (actualReesChart (I K) (Q K).s)
private abbrev g₀ := originalCobleDVRSecondGlobalDegreeOneArrow K (v K) (U K) (Q K).s

theorem literal_original_coble_actual_Ei_native_pointwise_pair_calibration_of_prescribed_contacts
    (ge : C₀ K ≃+* SrcA K)
    (ghe : Spec.map (CommRingCat.ofHom ge.toRingHom)≫j₀ K=originalCobleGammaConormalAChart K)
    (gx : Ffirst K) (ghx : gx∈(U K).val) (ghu : IsRegular (u K))
    (gRadius gOld : Γ(S₂ K,(T K).val))
    (gJ : (J K).ideal (T K)=Ideal.span {gRadius})
    (gI : (Videal K).ideal (T K)=Ideal.span {gOld})
    (gRegular : IsRegular gOld)
    (gRead : ∀ h : (⊤ : (Spec (R₀ K)).Opens)≤(g₀ K)⁻¹ᵁ (T K).val,
      (Scheme.ΓSpecIso (R₀ K)).hom ((g₀ K).appLE (T K).val ⊤ h gRadius) =
        algebraMap Γ(Ffirst K,(U K).val) (actualReesChart (I K) (Q K).s) (u K) ∧
      (Scheme.ΓSpecIso (R₀ K)).hom ((g₀ K).appLE (T K).val ⊤ h gOld) =
        reesChartRatio (I K) (Q K).s (Q K).t)
    (i : Fin 10) (F : OriginalCobleEiPhysicalCubicCalibrationData K (v K) i) (d t : ℕ)
    (r : ∀ b, C K i d t b)
    (hFields : ∀ b, OriginalCobleActualEulerPrincipalPrescribedContactFields K d t (P₀ K d t) b i
      (originalCobleOldEiCubicContactNeighbourhood K i F.c) gRadius gOld
      (originalCobleActualSecondRawPhysicalSourceFrame K (A₀ K) ghu (Q K).s t)
      (originalCobleActualSecondGammaAFiniteRawTargetFrame K d gx ghx) (r b))
    (m : AS K t ⟶ BS K d) (Dg : OriginalCobleEiPhysicalPairGlobalData K i d t m)
    (hV : ∀ b, (⊤ : (Spec (CommRingCat.of K)).Opens)≤(pt K b i)⁻¹ᵁ V K i d t r b)
    (k : Fin (t/2+1)) :
    let F₀ := originalCobleActualWPolynomialReadback K (v K) d t (P₀ K d t) ((AW K).map m)
    ∃ c₀ : K, ∃ raw : Bool→K,
      (∀ b, (PowerSeries.coeff t (branchSeriesMap K (a K b i) F₀)).coeff k.val =
        (ell K d*(H K b i)^d)*raw b*((originalCobleEulerAllBranchPolynomial K).derivative.eval (a K b i))^(t-2*k.val)) ∧
      (∀ b, c₀=ell K d*((H K b i)^6)^(d/6)*(((H K b i)^6*(CValue K F b)^2)⁻¹)^k.val*raw b) := by
  classical
  let G : OriginalCobleActualEulerPhysicalCommonData K :=
    ⟨ge,ghe,gx,ghx,ghu,gRadius,gOld,gJ,gI,gRegular,gRead⟩
  let Rb := fun b : Bool => (r b).r
  have hLoc (b : Bool) :=
    literal_original_coble_actual_Ei_chosen_single_contact_top_raw_local_factor_operand
      K G i d t b (r b) (hFields b).radius (hFields b).oldEquation
  have hTop (b : Bool) :=
    literal_original_coble_actual_Ei_native_original_pointwise_scalar_of_chosen_chart
      K i d t b (r b) m Dg gx ghx ghu ge ghe
      (hFields b).sourceFrame (hFields b).targetFrame (hLoc b) (hV b) k
  let normalPack (b : Bool) :=
    Stage18IntrinsicOldScalar.actual_original_Ei_intrinsic_contact_target_normal_pack
      K G i F d t Dg.extending b (r b)
      (hFields b).oldContained (hFields b).radius (hFields b).oldEquation
      (hFields b).targetFrame (hV b)
  have hValues (b : Bool) := stage20_exists_from_native_normal_pack (normalPack b)
  have hFirstOpen (b : Bool) :=
    original_coble_actual_Ei_physical_normal_first_open K i (Rb b).chart (r b).leT
  have hRadius (b : Bool) :=
    original_coble_actual_Ei_physical_normal_radius_trace K G i (Rb b).chart (r b).leT
      (hFields b).radius
  exact Stage18IntrinsicOldScalar.literal_actual_original_Ei_intrinsic_pair_calibration_from_native_traces_and_top
    K i d t m Dg F (P₀ K d t) k Rb hV (A₀ K) ghu (Q K).s
    (fun b => (r b).leT.trans (hT₁ K)) hFirstOpen hRadius
    (fun b => (hFields b).sourceFrame) hValues hTop

end EPIPaperISexticProj.E0AlgebraicSpecialization
