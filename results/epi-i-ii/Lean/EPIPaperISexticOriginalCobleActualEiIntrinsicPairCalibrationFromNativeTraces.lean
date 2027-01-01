import EPIPaperISexticOriginalCobleActualEiIntrinsicSingleContactFromSourceTrace
import EPIPaperISexticOriginalCobleActualEiCofinalTopFromRawCalibratedRatio

/-! Actual two-contact scalar calibration using one fixed extending
    Hom, one fixed all-chart Dg and one cubic F. Work in variable
    native charts, not a selected canonical G or a separately
    specialized source-frame equality. The already derived actual
    native hTop coefficient must be the residue of this very Dg
    at this very contact. Choose one global scalar once and the
    literal local coefficient for each b; variable trace proves
    the other half at both contacts. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualIdealRegularFrame
open EPI.ActualNativePulledIdealGeneratorFrameBasis EPI.ActualNativeRegularIdealTensorPower
open EPI.ActualNativeRegularIdealPullback EPI.ActualSiteTensorSection
open EPI.ActualOpenDualFrame EPI.ActualFieldPointRestrictScalar
open EPI.ActualAffineRefinementCoefficientNaturality
open Stage18PairNative
open EPIPaperI.CobleWBranchSeries EPIPaperI.CobleWeightedPowerSeriesReadback
open BiranII EPIPaperI.CobleSecondBlowupChart
open EPI.ActualNativeLaurentChartReadback EPI.ActualNativeRegularProductPullback
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev AW := (Scheme.Modules.pullback (originalCobleDVRSecondCentralToGlobal K (v K))) ⋙
  (Scheme.Modules.pullback (originalCobleDVRSecondGlobalWToCentral K (v K)))
private abbrev WP (d t : ℕ) := OriginalCobleActualWPolynomialFrameChart K (v K) d t
private abbrev pt (b : Bool) (i : Fin 10) :=
  originalCobleGammaAOrderedContactToExceptional K (b,originalCobleFinTenOrder i)
private abbrev a (b : Bool) (i : Fin 10) :=
  originalCobleEulerAllBranchParameter K (b,originalCobleFinTenOrder i)
private abbrev H (b : Bool) (i : Fin 10) := paramPolynomial (RingHom.id K) (a K b i) (formA K)
private abbrev CValue {i : Fin 10} (F : OriginalCobleEiPhysicalCubicCalibrationData K (v K) i) (b : Bool) :=
  F.κ*(originalCobleCubicOtherBranchProduct K (originalCobleFinTenOrder i)).eval (a K b i)/(H K b i)^3
private abbrev ell (d : ℕ) := originalCobleActualPlaneCutXzeroScalar K d
private abbrev rho (i : Fin 10) (d t : ℕ) (m : AS K t ⟶ BS K d)
    (Dg : OriginalCobleEiPhysicalPairGlobalData K i d t m)
    (k : Fin (t/2+1)) (r : FC K i d t) : Γ(E K i,V K i d t r) :=
  actualOriginalEiIntrinsicChartResidue K i d t m Dg k r
private abbrev s (i : Fin 10) (d t : ℕ) (m : AS K t ⟶ BS K d)
    (Dg : OriginalCobleEiPhysicalPairGlobalData K i d t m) (r : FC K i d t) : Γ(E K i,V K i d t r) :=
  actualOriginalEiIntrinsicChartTarget K i d t Dg.extending r
private abbrev η (i : Fin 10) (d t : ℕ) (b : Bool) (r : FC K i d t)
    (hV : (⊤ : (Spec (CommRingCat.of K)).Opens)≤(pt K b i)⁻¹ᵁ V K i d t r) :
    Γ(E K i,V K i d t r)→+*K :=
  actualFieldPointOpenCoeff (pt K b i) (V K i d t r) hV
private abbrev RawFirstData := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev RawFirstOpen (A : RawFirstData K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev RawCenter (A : RawFirstData K) :=
  (originalCobleDVRSecondCenter K (v K)).ideal (RawFirstOpen K A)
private abbrev RawPrincipal (A : RawFirstData K) (q : actualReesIndex (RawCenter K A)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (RawFirstOpen K A) q).val
private abbrev RawRadius (A : RawFirstData K) := originalCobleDVRActualGammaAFrameUnitSection K A
  (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev RawProjection := originalCobleDVRSecondGlobalProjection K (v K)

theorem actual_original_Ei_intrinsic_pair_calibration_from_native_traces_and_top
    (i : Fin 10) (d t : ℕ) (m : AS K t ⟶ BS K d)
    (Dg : OriginalCobleEiPhysicalPairGlobalData K i d t m)
    (F : OriginalCobleEiPhysicalCubicCalibrationData K (v K) i)
    (P₀ : WP K d t) (k : Fin (t/2+1)) (r : Bool→FC K i d t)
    (hV : ∀ b, (⊤ : (Spec (CommRingCat.of K)).Opens)≤(pt K b i)⁻¹ᵁ V K i d t (r b))
    (A : RawFirstData K) (hu : IsRegular (RawRadius K A))
    (q : actualReesIndex (RawCenter K A))
    (hS : ∀ b, (r b).chart.A.val≤RawPrincipal K A q)
    (hR : ∀ b, (r b).chart.A.val≤(RawProjection K)⁻¹ᵁ (RawFirstOpen K A).val)
    (hr : ∀ b, (r b).chart.radius=(RawProjection K).appLE (RawFirstOpen K A).val
      (r b).chart.A.val (hR b) (RawRadius K A))
    (ha : ∀ b, (r b).sourceFrame=nativeDirectSubopenFrame (hS b) (AS K t)
      (originalCobleActualSecondRawPhysicalSourceFrame K A hu q t))
    (hValues : ∀ b, ∃ n : Γ(E K i,V K i d t (r b)),
      ActualOriginalEiIntrinsicNormalChartCondition K i d t F (r b) n ∧
      η K i d t b (r b) (hV b) (s K i d t m Dg (r b))=ell K d*((H K b i)^6)^(d/6) ∧
      η K i d t b (r b) (hV b) n=((H K b i)^6*(CValue K F b)^2)⁻¹)
    (hTop : ∀ b, (PowerSeries.coeff t (branchSeriesMap K (a K b i)
      (originalCobleActualWPolynomialReadback K (v K) d t P₀ ((AW K).map m)))).coeff k.val =
      (ell K d*(H K b i)^d)*η K i d t b (r b) (hV b) (rho K i d t m Dg k (r b))*
      (originalCobleEulerAllBranchPolynomial K).derivative.eval (a K b i)^(t-2*k.val)) :
    ∃ c₀ : K, ∃ raw : Bool→K,
      (∀ b, (PowerSeries.coeff t (branchSeriesMap K (a K b i)
        (originalCobleActualWPolynomialReadback K (v K) d t P₀ ((AW K).map m)))).coeff k.val =
        (ell K d*(H K b i)^d)*raw b*
        (originalCobleEulerAllBranchPolynomial K).derivative.eval (a K b i)^(t-2*k.val)) ∧
      (∀ b, c₀=ell K d*((H K b i)^6)^(d/6)*
        (((H K b i)^6*(CValue K F b)^2)⁻¹)^k.val*raw b) := by
  let c₀ := (originalOldFibreSpecCoefficient (pt K false i)).hom
    (actual_original_Ei_intrinsic_global_physical_symbol_scalar K i d t m Dg F k).val
  let raw (b : Bool) := η K i d t b (r b) (hV b) (rho K i d t m Dg k (r b))
  refine ⟨c₀,raw,hTop,fun b => ?_⟩
  obtain ⟨n,hN,hs,hn⟩ := hValues b
  exact actual_original_Ei_intrinsic_single_contact_field_calibration_from_native_source_trace
    K i d t m Dg F k b (r b) (hV b) n A hu q (hS b) (hR b)
    (hr b) (ha b) hN hs hn

end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
