import EPIPaperISexticOriginalCobleDVRSecondEiCofinalBranchRefinement
import EPIActualRefinementCoefficientCommonOpenPullback

/-! The literal same actual polynomial localization factors through the
intersection of the very same actual W finite cell and the inverse image
of the actual total native open containing its cofinal chart. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules EPI.ActualAffineRefinementCoefficientNaturality
open EPIPaperI.CobleWBranchSeries
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev S₂ := OriginalCobleDVRSecondGlobalRees K v
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev P (d t : ℕ) := OriginalCobleActualWPolynomialFrameChart K v d t
private abbrev H := WChartRing K
private abbrev f := originalCobleDVRSecondGlobalWToCentral K v ≫ originalCobleDVRSecondCentralToGlobal K v
private abbrev L (D : H K) := Localization.Away D

theorem exists_original_Coble_actual_Ei_cofinal_W_open_factor
    (i : Fin 10) (d t : ℕ) (P₀ : P K v d t) (T : (S₂ K v).Opens)
    (x : PrimeSpectrum (H K)) (D : H K)
    (r : OriginalCobleActualEiCofinalBranchRefinement K v i d t P₀ T x D)
    (U : (S₂ K v).Opens) (hU : r.r.chart.A.val≤U) :
    let V := P₀.U ⊓ (f K v)⁻¹ᵁ U
    ∃ g : Spec (CommRingCat.of (L K r.data.d)) ⟶ V.toScheme,
      g≫V.ι=originalCobleWPolynomialCommonRefinementArrow K r.data.d P₀.affine≫P₀.U.ι := by
  let q := originalCobleWPolynomialCommonRefinementArrow K r.data.d P₀.affine
  have h := original_coble_actual_Ei_cofinal_branch_common_arrow K v i d t P₀ T x D r
  have h' : r.data.f≫r.r.chart.A.val.ι=(q≫P₀.U.ι)≫f K v :=
    h.trans (Category.assoc q P₀.U.ι (f K v)).symm
  exact exists_actual_common_open_factor_of_same_arrow (f K v) P₀.U r.r.chart.A.val U hU q r.data.f h'

end EPIPaperISexticProj.E0AlgebraicSpecialization
