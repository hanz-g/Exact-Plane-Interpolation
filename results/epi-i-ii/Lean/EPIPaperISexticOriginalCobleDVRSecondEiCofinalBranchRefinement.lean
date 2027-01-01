import EPIPaperISexticOriginalCobleDVRSecondEiCommonWChartCoefficient
import EPIActualAffinePolynomialCommonRefinement

/-! The actual labelled old exceptional contact selects one cofinal
framed chart. Refining the genuine W polynomial chart by a principal
denominator gives the same map into that chart and the same ambient
g-chart as the physical original branch map. The point/initial branch
arrow comparisons are supplied by the actual Euler geometry. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.Modules
open EPI.ActualAffinePolynomialCommonRefinement
open EPIPaperI.CobleWBranchSeries
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y₂ := OriginalCobleDVRSecondGlobalRees K v
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev C (i : Fin 10) (d t : ℕ) := OriginalCobleActualEiWeightedFramedChart K v i d (d/6) t
private abbrev P (d t : ℕ) := OriginalCobleActualWPolynomialFrameChart K v d t
private abbrev H := WChartRing K
private abbrev wProj := originalCobleDVRSecondGlobalWToCentral K v ≫ originalCobleDVRSecondCentralToGlobal K v

def originalCobleActualWPolynomialFullToSecond (d t : ℕ) (P₀ : P K v d t) :
    Spec (CommRingCat.of (H K)) ⟶ Y₂ K v :=
  P₀.affine.inv ≫ (P₀.U.ι ≫ wProj K v)

theorem original_coble_actual_W_polynomial_localization_full_arrow
    (d t : ℕ) (P₀ : P K v d t) (D : H K) :
    localizationArrow D ≫ originalCobleActualWPolynomialFullToSecond K v d t P₀ =
      originalCobleWPolynomialCommonRefinementArrow K D P₀.affine ≫ (P₀.U.ι ≫ wProj K v) := by
  unfold localizationArrow originalCobleActualWPolynomialFullToSecond originalCobleWPolynomialCommonRefinementArrow
  rw [Category.assoc]

structure OriginalCobleActualEiCofinalBranchRefinement (i : Fin 10) (d t : ℕ)
    (P₀ : P K v d t) (T : (Y₂ K v).Opens) (x : PrimeSpectrum (H K)) (D : H K) where
  r : C K v i d t
  leT : r.chart.A.val ≤ T
  data : PrincipalRefinementData (originalCobleActualWPolynomialFullToSecond K v d t P₀)
    r.chart.A.val x D

theorem exists_original_coble_actual_Ei_cofinal_branch_refinement
    (i : Fin 10) (d t : ℕ) (P₀ : P K v d t) (T : (Y₂ K v).Opens)
    (x : PrimeSpectrum (H K)) (y : E K i) (D : H K)
    (hx : originalCobleActualWPolynomialFullToSecond K v d t P₀ x = originalCobleActualEiToSecond K v i y)
    (hy : originalCobleActualEiToSecond K v i y ∈ T) (hD : x ∈ PrimeSpectrum.basicOpen D) :
    Nonempty (OriginalCobleActualEiCofinalBranchRefinement K v i d t P₀ T x D) := by
  obtain ⟨r,hT,hr⟩ := exists_original_coble_actual_Ei_weighted_framed_chart K v i d (d/6) t T y hy
  obtain ⟨data⟩ := actual_principal_refinement_with_old_denominator
    (originalCobleActualWPolynomialFullToSecond K v d t P₀) x r.chart.A.val (hx.symm ▸ hr) D hD
  exact ⟨⟨r,hT,data⟩⟩

theorem original_coble_actual_Ei_cofinal_branch_common_arrow
    (i : Fin 10) (d t : ℕ) (P₀ : P K v d t) (T : (Y₂ K v).Opens)
    (x : PrimeSpectrum (H K)) (D : H K)
    (r : OriginalCobleActualEiCofinalBranchRefinement K v i d t P₀ T x D) :
    r.data.f ≫ r.r.chart.A.val.ι =
      originalCobleWPolynomialCommonRefinementArrow K r.data.d P₀.affine ≫
        (P₀.U.ι ≫ wProj K v) :=
  r.data.over.trans (original_coble_actual_W_polynomial_localization_full_arrow K v d t P₀ r.data.d)

theorem original_coble_actual_Ei_cofinal_branch_over_same_ambient
    (i : Fin 10) (d t : ℕ) (P₀ : P K v d t) (T : (Y₂ K v).Opens)
    (x : PrimeSpectrum (H K)) (D : H K)
    (r : OriginalCobleActualEiCofinalBranchRefinement K v i d t P₀ T x D)
    (gOld : Spec (CommRingCat.of (Localization.Away D)) ⟶ T.toScheme)
    (hgOld : gOld ≫ T.ι = localizationArrow D ≫ originalCobleActualWPolynomialFullToSecond K v d t P₀) :
    r.data.f ≫ (Y₂ K v).homOfLE r.leT = Spec.map (CommRingCat.ofHom r.data.ρ) ≫ gOld := by
  apply (cancel_mono T.ι).1
  rw [Category.assoc,Scheme.homOfLE_ι,r.data.over,Category.assoc,hgOld,← Category.assoc,r.data.localization]

end EPIPaperISexticProj.E0AlgebraicSpecialization
