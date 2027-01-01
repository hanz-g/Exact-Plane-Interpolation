import EPIPaperISexticOriginalCobleActualEiPhysicalContactTopAndResidueSameFieldResidue

/-! The exact field-open inclusion for the selected native contact.
    Only its actual e/he arrow and actual refinement are needed; no
    global common G, cubic, extending Hom or normal/raw coefficient
    data. Obtain the original denominator from that SAME contact's
    basic-open membership and use the strict cofinal residue theorem
    on its literal full scheme arrow. -/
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
private abbrev C₀ := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K)
private abbrev j₀ := originalCobleDVRSecondCenterAffineChart K (v K) (U K)

theorem original_coble_actual_Ei_native_contact_field_inclusion_from_arrow
    (e : C₀ K ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j₀ K=originalCobleGammaConormalAChart K)
    (i : Fin 10) (d t : ℕ) (b : Bool) (r : C K i d t b) :
    (⊤ : (Spec (CommRingCat.of K)).Opens)≤(pt K b i)⁻¹ᵁ (f K i ⁻¹ᵁ r.r.chart.A.val) := by
  have hD : branchPointEval K (a K b i) r.data.d≠0 :=
    (original_coble_branch_field_point_mem_basicOpen_iff K (a K b i) (z₀ K) r.data.d).mp r.data.contains
  let P := P₀ K d t
  let hP := original_Coble_W_canonical_actual_framed_polynomial_cell_arrow K d t p₀
  have hPt : Spec.map (CommRingCat.ofHom (branchPointEval K (a K b i)))≫
      originalCobleActualWPolynomialFullToSecond K (v K) d t P=pt K b i≫f K i :=
    (congrArg (Spec.map (CommRingCat.ofHom (branchPointEval K (a K b i)))≫·)
      (original_coble_actual_Euler_framed_finite_chart_full_arrow K d t P hP)).trans
      (originalCobleDVRActualEulerBranchPolynomialPoint_over_old_contact K e b i he)
  obtain ⟨hV,_⟩ := original_coble_actual_Ei_cofinal_contact_residue K (v K) i d t P (T K).val
    (a K b i) (z₀ K) (D K b i) r (pt K b i) hPt hD
  exact hV

end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage16NativeContactReadback
