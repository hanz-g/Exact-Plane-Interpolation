import EPIPaperISexticOriginalCobleDVRSecondActualEulerPrescribedContact
import EPIPaperISexticOriginalCobleActualPrescribedCofinalBranchEquations
import EPIPaperISexticOriginalCobleEulerBranchRadiusDerivative

/-! On the exact cofinal refinement whose generators are the
same chosen physical u,w, the two unit evaluations are P′(a) and 1,
not arbitrary branch factors. This consumes the actual original
ambient g branch equations and the true polynomial chart arrow. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualAffinePolynomialCommonRefinement EPI.ActualNativeLaurentChartReadback
open EPIPaperI.CobleWBranchSeries EPIPaperI.CobleWeightedPowerSeriesReadback
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A₀ K)
private abbrev C₀ := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K)
private abbrev j := originalCobleDVRSecondCenterAffineChart K (v K) (U K)
private abbrev S₂ := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev T := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K)
  (originalCobleDVRActualGammaAFiniteCentralPair K (A₀ K) (Q K))
private abbrev i (b : Bool) (k : Fin 10) : ActualE0BranchIndex := (b,originalCobleFinTenOrder k)
private abbrev a := originalCobleEulerAllBranchParameter K
private abbrev D (b : Bool) (k : Fin 10) := originalCobleActualEulerBranchDenominator K (i b k)
private abbrev z : Spec (CommRingCat.of K) := ⟨⊥,Ideal.isPrime_bot⟩
private abbrev P (d t : ℕ) := OriginalCobleActualWPolynomialFrameChart K (v K) d t
private abbrev J := originalCobleDVRSecondPulledFirstExceptionalIdeal K (v K)
private abbrev V := originalCobleDVRSecondActualOldAmbientIdeal K (v K)
private abbrev AS (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
private abbrev BS (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev w := originalCobleDVRSecondGlobalWToCentral K (v K)≫originalCobleDVRSecondCentralToGlobal K (v K)

private abbrev H := WChartRing K
private abbrev L (D : H K) := Localization.Away D
private abbrev g (e : C₀ K ≃+* SrcA K) (b : Bool) (k : Fin 10) :=
  originalCobleDVRActualEulerBranchAmbientOpenArrow K (A₀ K) (Q K) e (i b k)

theorem original_coble_actual_Euler_prescribed_contact_local_factors
    (d t : ℕ) (P₀ : P K d t)
    (hP : P₀.affine.inv≫P₀.U.ι=originalCobleDVRSecondActualEulerPolynomialCell K 1 0)
    (e : C₀ K ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K=originalCobleGammaConormalAChart K)
    (b : Bool) (k : Fin 10)
    (u₀ w₀ : Γ(S₂ K,(T K).val))
    (r : originalCobleActualEulerPrescribedContactRefinement K d t P₀ b k)
    (hu : r.r.chart.radius = (S₂ K).presheaf.map (homOfLE r.leT).op u₀)
    (hw : r.r.chart.oldEquation = (S₂ K).presheaf.map (homOfLE r.leT).op w₀)
    (hUnit : IsUnit (algebraMap (H K) (L K (D K b k))
      (Polynomial.C (originalCobleActualEulerBranchOtherFactors K (i b k)))))
    (hR : originalCobleActualEiCommonWChartRingMap K (D K b k) (T K).val (g K e b k) u₀ =
      algebraMap (H K) (L K (D K b k)) (Y K-Polynomial.C (Polynomial.C (a K (i b k)))) *
      algebraMap (H K) (L K (D K b k)) (Polynomial.C (originalCobleActualEulerBranchOtherFactors K (i b k))))
    (hS : originalCobleActualEiCommonWChartRingMap K (D K b k) (T K).val (g K e b k) w₀ =
      algebraMap (H K) (L K (D K b k)) (Z K-(Y K)^2)) :
    ∃ hD' : branchPointEval K (a K (i b k)) r.data.d≠0,
      ∃ rad slope : (L K r.data.d)ˣ,
        originalCobleActualEiCommonWChartRingMap K r.data.d r.r.chart.A.val r.data.f r.r.chart.radius =
          algebraMap (H K) (L K r.data.d) (Y K-Polynomial.C (Polynomial.C (a K (i b k))))*↑rad ∧
        originalCobleActualEiCommonWChartRingMap K r.data.d r.r.chart.A.val r.data.f r.r.chart.oldEquation =
          algebraMap (H K) (L K r.data.d) (Z K-(Y K)^2)*↑slope ∧
        branchLocalPointEval K (a K (i b k)) r.data.d hD' ↑rad =
          (originalCobleEulerAllBranchPolynomial K).derivative.eval (a K (i b k)) ∧
        branchLocalPointEval K (a K (i b k)) r.data.d hD' ↑slope = 1 := by
  let g₀ := g K e b k
  let rad : (L K (D K b k))ˣ := hUnit.unit
  have hRad : (↑rad : L K (D K b k)) =
      algebraMap (H K) (L K (D K b k)) (Polynomial.C (originalCobleActualEulerBranchOtherFactors K (i b k))) :=
    hUnit.unit_spec
  have hR' : originalCobleActualEiCommonWChartRingMap K (D K b k) (T K).val g₀ u₀ =
      algebraMap (H K) (L K (D K b k)) (Y K-Polynomial.C (Polynomial.C (a K (i b k))))*↑rad := by
    rw [hRad]
    exact hR
  have hS' : originalCobleActualEiCommonWChartRingMap K (D K b k) (T K).val g₀ w₀ =
      algebraMap (H K) (L K (D K b k)) (Z K-(Y K)^2)*↑(1 : (L K (D K b k))ˣ) := by
    rw [Units.val_one,mul_one]
    exact hS
  have hFull := original_coble_actual_Euler_framed_finite_chart_full_arrow K d t P₀ hP
  have hg : g₀≫(T K).val.ι = localizationArrow (D K b k)≫
      originalCobleActualWPolynomialFullToSecond K (v K) d t P₀ :=
    (originalCobleDVRActualEulerBranchAmbientOpenArrow_over_cell K e (i b k) he).trans
      (congrArg (localizationArrow (D K b k)≫·) hFull.symm)
  have hD : branchPointEval K (a K (i b k)) (D K b k)≠0 :=
    originalCobleActualEulerBranchDenominator_at_branch_ne_zero K (i b k)
  obtain ⟨hD',hR'',hS'',hRad',hSlope'⟩ :=
    original_coble_actual_prescribed_cofinal_branch_equations K (v K) k d t P₀ (T K)
      (a K (i b k)) (z K) (D K b k) r g₀ hg u₀ w₀ hu hw rad 1 hD hR' hS'
  exact ⟨hD',Units.map r.data.ρ.toMonoidHom rad,Units.map r.data.ρ.toMonoidHom 1,hR'',hS'',
    hRad'.trans (original_coble_actual_Euler_branch_radius_unit_derivative K (i b k) hD rad hRad),
    hSlope'.trans (by rw [Units.val_one,map_one])⟩
end EPIPaperISexticProj.E0AlgebraicSpecialization
