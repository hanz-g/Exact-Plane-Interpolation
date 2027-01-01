import EPIPaperISexticOriginalCobleDVRSecondActualEulerProduct
import EPIPaperISexticOriginalCobleDVRActualEulerBranchFirstCoefficient
import EPIPaperISexticOriginalCobleDVRSecondEiCofinalContactResidue

/-! The true a^12 value of the physical α survives the SAME
cofinal weighted chart and additional branch denominator. The
actual scalar on the original E_i is its genuine closed residue,
not an independently evaluated model scalar. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules BiranII
open EPI.ActualAffinePolynomialCommonRefinement EPI.ActualAffineRefinementCoefficientNaturality
open EPIPaperI.CobleWBranchSeries EPIPaperI.CobleWeightedPowerSeriesReadback
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A₀ K)
private abbrev F := originalCobleDVRFirstGlued K (v K)
private abbrev X := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev C₀ := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K)
private abbrev T := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K)
  (originalCobleDVRActualGammaAFiniteCentralPair K (A₀ K) (Q K))
private abbrev j := originalCobleDVRSecondCenterAffineChart K (v K) (U K)
private abbrev p := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev α := originalCobleDVRActualGammaAFrameUnitSection K (A₀ K) (A₀ K).α
private abbrev H := WChartRing K
private abbrev L (D : H K) := Localization.Away D
private abbrev i (b : Bool) (k : Fin 10) : ActualE0BranchIndex := (b,originalCobleFinTenOrder k)
private abbrev a := originalCobleEulerAllBranchParameter K
private abbrev D (b : Bool) (k : Fin 10) := originalCobleActualEulerBranchDenominator K (i b k)
private abbrev z : Spec (CommRingCat.of K) := ⟨⊥,Ideal.isPrime_bot⟩
private abbrev P (d t : ℕ) := OriginalCobleActualWPolynomialFrameChart K (v K) d t
private abbrev g (e : C₀ K ≃+* SrcA K) (b : Bool) (k : Fin 10) :=
  originalCobleDVRActualEulerBranchAmbientOpenArrow K (A₀ K) (Q K) e (i b k)
private abbrev hT := original_Coble_actual_GammaA_corrected_g_over_first_open K (A₀ K) (Q K)

theorem original_coble_actual_Ei_cofinal_alpha_value
    (d t : ℕ) (P₀ : P K d t) (e : C₀ K ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K=originalCobleGammaConormalAChart K)
    (b : Bool) (k : Fin 10)
    (r : OriginalCobleActualEiCofinalBranchRefinement K (v K) k d t P₀ (T K).val
      (Spec.map (CommRingCat.ofHom (branchPointEval K (a K (i b k)))) (z K)) (D K b k))
    (hg : g K e b k≫(T K).val.ι=localizationArrow (D K b k)≫originalCobleActualWPolynomialFullToSecond K (v K) d t P₀)
    (hD' : branchPointEval K (a K (i b k)) r.data.d≠0) :
    branchLocalPointEval K (a K (i b k)) r.data.d hD'
      (originalCobleActualEiCommonWChartRingMap K r.data.d r.r.chart.A.val r.data.f
        ((p K).appLE (U K).val r.r.chart.A.val (r.leT.trans (hT K)) (α K))) =
      (a K (i b k))^12 := by
  let ρ := r.data.ρ
  let ε := branchLocalPointEval K (a K (i b k)) r.data.d hD'
  let E := originalCobleActualEulerBranchPointRead K (i b k)
  let g₀ := g K e b k
  let g₁ := r.data.f≫(X K).homOfLE r.leT
  let x : Γ(X K,(T K).val) := (p K).appLE (U K).val (T K).val (hT K) (α K)
  let y : Γ(X K,r.r.chart.A.val) := (p K).appLE (U K).val r.r.chart.A.val (r.leT.trans (hT K)) (α K)
  have hG : g₁=Spec.map (CommRingCat.ofHom ρ)≫g₀ :=
    original_coble_actual_Ei_cofinal_branch_over_same_ambient K (v K) k d t P₀ (T K).val _ (D K b k) r g₀ hg
  have hY : (X K).presheaf.map (homOfLE r.leT).op x=y :=
    ConcreteCategory.congr_hom ((p K).appLE_map (hT K) (homOfLE r.leT).op) (α K)
  have hMap : originalCobleActualEiCommonWChartRingMap K r.data.d r.r.chart.A.val r.data.f y =
      ρ (originalCobleDVRActualEulerBranchAmbientSectionMap K (A₀ K) (Q K) e (i b k) x) := by
    have h₁ := actual_refinement_coefficient_nested_open r.leT r.data.f x
    have h₂ : originalCobleActualEiCommonWChartRingMap K r.data.d (T K).val g₁ x =
        ρ (originalCobleActualEiCommonWChartRingMap K (D K b k) (T K).val g₀ x) :=
      (congrArg (fun z => originalCobleActualEiCommonWChartRingMap K r.data.d (T K).val z x) hG).trans
        (actual_refinement_coefficient_precompose_Spec_map (T K).val g₀ ρ x)
    exact (congrArg (originalCobleActualEiCommonWChartRingMap K r.data.d r.r.chart.A.val r.data.f) hY.symm).trans
      (h₁.symm.trans h₂)
  have hE : ε.comp ρ=E := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (D K b k))
    apply RingHom.ext
    intro z
    change ε (ρ (algebraMap (H K) (L K (D K b k)) z))=E (algebraMap (H K) (L K (D K b k)) z)
    exact (congrArg ε (RingHom.congr_fun r.data.scalar z)).trans
      ((branchLocalPointEval_polynomial K (a K (i b k)) r.data.d hD' z).trans
        (originalCobleActualEulerBranchPointRead_polynomial K (i b k) z).symm)
  exact (congrArg ε hMap).trans
    ((RingHom.congr_fun hE _).trans (original_coble_actual_Euler_branch_first_alpha_value K (A₀ K) (Q K) e he (i b k)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
