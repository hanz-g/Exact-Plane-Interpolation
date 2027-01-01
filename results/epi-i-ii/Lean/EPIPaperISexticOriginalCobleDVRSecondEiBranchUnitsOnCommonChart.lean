import EPIPaperISexticOriginalCobleActualEiWeightedCompareAmbientGenerators
import EPIPaperISexticOriginalCobleDVRSecondEiCommonWChartCoefficient
import EPIActualAffineRefinementCoefficientNaturality
import EPICobleBranchUnitTransferCommonRefinement

/-! Bind the same original native J₂/old-component ideal generators
to the scalar map on any genuinely smaller weighted chart. The ambient
branch equations are geometric, but the passage from them to the
smaller true cofinal chart is now a consequence, not new hypotheses. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.IdealSheafData
open EPI.ActualAffineRefinementCoefficientNaturality
open EPIPaperI.CobleWBranchSeries EPIPaperI.CobleWeightedPowerSeriesReadback
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev S₂ := OriginalCobleDVRSecondGlobalRees K v
private abbrev C (i : Fin 10) := OriginalCobleActualEiWeightedChart K v i
private abbrev J := originalCobleDVRSecondPulledFirstExceptionalIdeal K v
private abbrev V := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev H := WChartRing K
private abbrev L (D : H K) := Localization.Away D

theorem original_coble_actual_Ei_branch_units_on_common_chart
    (i : Fin 10) (r : C K v i) (U : (S₂ K v).affineOpens)
    (h : r.A.val ≤ U.val) (a : K) (D : H K)
    (g : Spec (CommRingCat.of (L K D)) ⟶ r.A.val.toScheme)
    (u₀ v₀ : Γ(S₂ K v,U.val))
    (hJ : (J K v).ideal U = Ideal.span {u₀})
    (hV : (V K v).ideal U = Ideal.span {v₀})
    (rad slope : (L K D)ˣ)
    (hR : originalCobleActualEiCommonWChartRingMap K D U.val (g ≫ (S₂ K v).homOfLE h) u₀ =
      algebraMap (H K) (L K D) (Y K-Polynomial.C (Polynomial.C a))*↑rad)
    (hS : originalCobleActualEiCommonWChartRingMap K D U.val (g ≫ (S₂ K v).homOfLE h) v₀ =
      algebraMap (H K) (L K D) (Z K-(Y K)^2)*↑slope) :
    ∃ β δ : (L K D)ˣ,
      originalCobleActualEiCommonWChartRingMap K D r.A.val g r.radius =
        algebraMap (H K) (L K D) (Y K-Polynomial.C (Polynomial.C a))*↑β ∧
      originalCobleActualEiCommonWChartRingMap K D r.A.val g r.oldEquation =
        algebraMap (H K) (L K D) (Z K-(Y K)^2)*↑δ := by
  obtain ⟨α,γ,hU,hW⟩ := original_coble_actual_Ei_weighted_generators_compare_ambient
    K v i r U h u₀ v₀ hJ hV
  let F := originalCobleActualEiCommonWChartRingMap K D U.val (g ≫ (S₂ K v).homOfLE h)
  let q := originalCobleActualEiCommonWChartRingMap K D r.A.val g
  let j := ((S₂ K v).presheaf.map (homOfLE h).op).hom
  have hF : F = q.comp j := by
    apply RingHom.ext
    intro b
    exact actual_refinement_coefficient_nested_open h g b
  exact branch_transfer_pair_via_common_ring K a D F q j hF u₀ v₀ r.radius r.oldEquation α γ
    hU hW rad slope hR hS

end EPIPaperISexticProj.E0AlgebraicSpecialization
