import EPIPaperISexticOriginalCobleWActualFiniteCommonOpenCoefficient
import EPIPaperICobleWeightedCommonBranchTopCoefficient

/-! Exact field value of the globally common scalar ell_d times
the horizontal H^d on the same genuine localized finite W cell.
No new branch coefficient unit is chosen here. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory Opposite
open EPI.ActualAffineRefinementCoefficientNaturality
open EPIPaperI.CobleWBranchSeries EPIPaperI.CobleWeightedPowerSeriesReadback
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev y := originalCobleDVRSecondActualEulerBaseProjection K
private abbrev Z₀ := Proj.basicOpen (grade K) (coordZ K)
private abbrev H := WChartRing K
private abbrev L (D : H K) := Localization.Away D

theorem original_coble_actual_W_finite_common_open_calibrated_field_value
    (U V : (W K).Opens) (hV : V≤U)
    (e : U.toScheme ≅ Spec (CommRingCat.of (H K)))
    (he : e.inv≫U.ι=originalCobleDVRSecondActualEulerPolynomialCell K 1 0)
    (D : H K) (g : Spec (CommRingCat.of (L K D)) ⟶ V.toScheme)
    (h : g≫V.ι=(Spec.map (CommRingCat.ofHom (algebraMap (H K) (L K D)))≫e.inv)≫U.ι)
    (hU : U≤(y K)⁻¹ᵁ Z₀ K)
    (T : (Proj (grade K)).Opens) (hZ : T≤Z₀ K) (hT : V≤(y K)⁻¹ᵁ T)
    (ell a : K) (d : ℕ) (hD : branchPointEval K a D≠0) :
    let s := (Proj (grade K)).presheaf.map (homOfLE hZ).op (originalCobleGammaFormA_Z_section K)
    let r : Γ(W K,V) := ((originalCobleSecondWToK K (v K)).appLE ⊤ V le_top
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ell))*((y K).appLE T V hT (s^d))
    branchLocalPointEval K a D hD (actualRefinementCoefficient V g r)=ell*(a^2)^d := by
  let s := (Proj (grade K)).presheaf.map (homOfLE hZ).op (originalCobleGammaFormA_Z_section K)
  let c := ((originalCobleSecondWToK K (v K)).appLE ⊤ V le_top
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ell))
  let φ : Γ(W K,V)→+*L K D := actualRefinementCoefficient V g
  let ε := branchLocalPointEval K a D hD
  let ρ := algebraMap (H K) (L K D)
  have hH := original_coble_actual_W_finite_common_open_formA_coordinate K U V hV e he D g h hU T hZ hT
  have hc := original_coble_actual_W_finite_common_open_structural_scalar K U V hV e he D g h ell
  have hec : ε (φ c)=ell := by
    rw [show φ c=ρ (algebraMap K (H K) ell) from hc,branchLocalPointEval_polynomial]
    change (Polynomial.C (Polynomial.C ell)).eval₂ (Polynomial.evalRingHom a) (a^2)=ell
    rw [Polynomial.eval₂_C]
    exact Polynomial.eval_C
  have heH : ε (φ ((y K).appLE T V hT s))=a^2 := by
    rw [show φ ((y K).appLE T V hT s)=ρ (Polynomial.C ((Polynomial.X : K[X])^2)) from hH,
      branchLocalPointEval_polynomial]
    change (Polynomial.C ((Polynomial.X : K[X])^2)).eval₂ (Polynomial.evalRingHom a) (a^2)=a^2
    rw [Polynomial.eval₂_C]
    exact (map_pow (Polynomial.evalRingHom a) Polynomial.X 2).trans (congrArg (·^2) Polynomial.eval_X)
  change ε (φ (c*((y K).appLE T V hT (s^d))))=ell*(a^2)^d
  rw [map_mul,map_mul,map_pow ((y K).appLE T V hT).hom,map_pow,map_pow,hec,heH]
end EPIPaperISexticProj.E0AlgebraicSpecialization
