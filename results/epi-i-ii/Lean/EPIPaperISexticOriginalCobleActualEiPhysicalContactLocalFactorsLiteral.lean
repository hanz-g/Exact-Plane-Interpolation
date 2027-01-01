import EPIPaperISexticOriginalCobleActualEiPhysicalContactLocalFactors
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.LiteralPhysicalContactFactors
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open EPIPaperI.CobleWBranchSeries EPIPaperI.CobleWeightedPowerSeriesReadback
open EPI.ActualAffinePolynomialCommonRefinement EPI.ActualNativeLaurentChartReadback
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A₀ K)
private abbrev S₂ := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev j := originalCobleDVRSecondActualOldAmbientInclusion K (v K)
private abbrev T := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K)
  (originalCobleDVRActualGammaAFiniteCentralPair K (A₀ K) (Q K))
private abbrev T₁ := (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K) (Q K).s).val
private abbrev hT₁ : (T K).val≤T₁ K :=
  (originalCobleDVRSecondGlobalPrincipalOpen_is_degreeOne_range K (v K) (U K) (Q K).s).ge
private abbrev i (b : Bool) (k : Fin 10) : ActualE0BranchIndex := (b,originalCobleFinTenOrder k)
private abbrev a := originalCobleEulerAllBranchParameter K
private abbrev z : Spec (CommRingCat.of K) := ⟨⊥,Ideal.isPrime_bot⟩
private abbrev P₀ (d t : ℕ) : OriginalCobleActualWPolynomialFrameChart K (v K) d t :=
  originalCobleWCanonicalActualFramedPolynomialCell K d t (⟨1⟩,⟨0⟩)
private abbrev AS (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
private abbrev BS (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
private abbrev H := WChartRing K
private abbrev L (D : H K) := Localization.Away D

theorem literal_original_coble_actual_Ei_physical_contact_local_factors
    (k : Fin 10) (d t : ℕ) (G : OriginalCobleActualEulerPhysicalCommonData K) (b : Bool)
    (r : originalCobleActualEulerPrescribedContactRefinement K d t (P₀ K d t) b k)
    (hr : r.r.chart.radius=(S₂ K).presheaf.map (homOfLE r.leT).op G.radius)
    (hw : r.r.chart.oldEquation=(S₂ K).presheaf.map (homOfLE r.leT).op G.oldEquation) :
    ∃ hD : branchPointEval K (a K (i b k)) r.data.d≠0,
      ∃ rad slope : (L K r.data.d)ˣ,
        originalCobleActualEiCommonWChartRingMap K r.data.d r.r.chart.A.val r.data.f r.r.chart.radius =
          algebraMap (H K) (L K r.data.d) (Y K-Polynomial.C (Polynomial.C (a K (i b k))))*↑rad ∧
        originalCobleActualEiCommonWChartRingMap K r.data.d r.r.chart.A.val r.data.f r.r.chart.oldEquation =
          algebraMap (H K) (L K r.data.d) (Z K-(Y K)^2)*↑slope ∧
        branchLocalPointEval K (a K (i b k)) r.data.d hD ↑rad =
          (originalCobleEulerAllBranchPolynomial K).derivative.eval (a K (i b k)) ∧
        branchLocalPointEval K (a K (i b k)) r.data.d hD ↑slope=1 :=
  original_coble_actual_Ei_physical_contact_local_factors K k d t G b r hr hw
end EPIPaperISexticProj.E0AlgebraicSpecialization.LiteralPhysicalContactFactors
