import EPIPaperISexticOriginalCobleActualEiPhysicalContactTopAndResidueAliasesOpen
import EPIPaperISexticOriginalCobleActualEiPhysicalContactTopAndResidueAliasesFrames
import EPIPaperISexticOriginalCobleActualEiPhysicalContactTopAndResidueAliasesChart

noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage16NativeContactReadback
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativeAmbientHomCoefficientOverlap EPI.ActualNativeLaurentChartReadback
open EPI.ActualAffineRefinementCoefficientNaturality EPI.ActualFieldPointRestrictScalar
open EPIPaperI.CobleWBranchSeries EPIPaperI.CobleWeightedPowerSeriesReadback
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedAssociatedGradedIndependence EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial BigOperators
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem stage16_actual_contact_same_field_residue
  (G : OriginalCobleActualEulerPhysicalCommonData K) (i : Fin 10) (d t : ℕ) (b : Bool)
    (r : C K i d t b)
    (hD : branchPointEval K (a K b i) r.data.d ≠ 0) :
    let R := r.r.chart.A.val
    let V := f K i ⁻¹ᵁ R
    ∃ hV : (⊤ : (Spec (CommRingCat.of K)).Opens)≤(pt K b i) ⁻¹ᵁ V,
      ∀ c : Γ(S₂ K,R),
        branchLocalPointEval K (a K b i) r.data.d hD
          (originalCobleActualEiCommonWChartRingMap K r.data.d R r.data.f c) =
          actualFieldPointOpenCoeff (pt K b i) V hV
            (originalCobleActualEiWeightedResidueRead K (v K) i r.r.chart c) := by
  let P := P₀ K d t
  let hP := original_Coble_W_canonical_actual_framed_polynomial_cell_arrow K d t p₀
  have hPt : Spec.map (CommRingCat.ofHom (branchPointEval K (a K b i)))≫
      originalCobleActualWPolynomialFullToSecond K (v K) d t P=pt K b i≫f K i :=
    (congrArg (Spec.map (CommRingCat.ofHom (branchPointEval K (a K b i)))≫·)
      (original_coble_actual_Euler_framed_finite_chart_full_arrow K d t P hP)).trans
      (originalCobleDVRActualEulerBranchPolynomialPoint_over_old_contact K G.e b i G.he)
  exact original_coble_actual_Ei_cofinal_contact_residue K (v K) i d t P (T K).val
    (a K b i) (z₀ K) (D K b i) r (pt K b i) hPt hD

end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage16NativeContactReadback
