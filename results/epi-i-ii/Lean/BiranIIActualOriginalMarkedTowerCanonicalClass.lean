import BiranIIActualOriginalMarkedStageCanonicalClass
import BiranIIActualOriginalPlaneCanonicalClass
import BiranIIActualOriginalFiniteMarkedTowerTotalTransforms

/-! Actual canonical bundle class on the exact original arbitrarily
long finite succession of point blowups of the original plane. The
induction follows the supplied literal total-transform roster, not
a new choice of H or exceptional classes. Every preceding exceptional
class is pulled back along the actual next marked blowup. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_marked_tower_canonical_class
    {k : Type u} [Field k] {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {n : ℕ}
    {T : OriginalMarkedPlaneTower k X π n}
    {H : LineBundleClass X} {E : Fin n → LineBundleClass X}
    (hRoster : OriginalMarkedTotalTransformRoster k T H E) :
    let _ : X.Over (Spec (.of k)) := ⟨π⟩
    ∃ (sm : SmoothOfRelativeDimension 2 π),
      let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)) := sm
      mk (X.canonicalBundle k 2) = H^(-3 : ℤ) * ∏ i, E i := by
  classical
  induction hRoster with
  | base =>
    intro ov
    let P := originalPlane k
    let π₀ : P ⟶ Spec (.of k) := Proj.toSpecCoeff (grade k)
    let _ : P.Over (Spec (.of k)) := ov
    let sm : SmoothOfRelativeDimension 2 π₀ := EPI.Incidence.Coble.ProperBridge.smooth_space k 2
    refine ⟨sm,?_⟩
    let _ : SmoothOfRelativeDimension 2 (P ↘ Spec (.of k)) := sm
    have hRoot := actual_original_plane_canonical_class k
    simpa only [Fin.prod_univ_zero,mul_one] using hRoot
  | @step Y π n r T m hp distinct H E _hPrior hCart ih =>
    intro ovX
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let X := I.blowup
    let β : X ⟶ Y := I.blowupToBase
    let _ : X.Over (Spec (.of k)) := ovX
    let _ : Y.Over (Spec (.of k)) := ⟨π⟩
    obtain ⟨smY,hKY⟩ := ih
    let _ : SmoothOfRelativeDimension 2 π := smY
    let _ : SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k)) := smY
    obtain ⟨_H₀,_E₀,_hRosterY,hBasisY⟩ :=
      actual_original_finite_marked_tower_total_transforms T
    let _ : IsIntegral Y := hBasisY.1
    let _ : IsProper π := hBasisY.2.1
    have hProjY : let _ : Y.Over (Spec (.of k)) := ⟨π⟩; Y.IsProjectiveOver k :=
      hBasisY.2.2.2.1
    let smX : SmoothOfRelativeDimension 2 (β ≫ π) := smooth_marks π m hp distinct
    let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)) := smX
    obtain ⟨hCart',hKX⟩ := actual_original_marked_stage_canonical_class π hProjY m hp distinct
    have hEqCart : hCart' = hCart := Subsingleton.elim _ _
    subst hCart'
    let A (j : Fin r) : LineBundleClass X := (mk (hCart j).toInvertibleSheaf)⁻¹
    let H' := LineBundleClass.pullback β H
    let E' : Fin (n+r) → LineBundleClass X :=
      Fin.addCases (fun i => LineBundleClass.pullback β (E i)) A
    have hPullProd : LineBundleClass.pullback β (∏ i, E i) =
        ∏ i, LineBundleClass.pullback β (E i) :=
      map_prod (LineBundleClass.pullbackHom β) E Finset.univ
    have hPull : LineBundleClass.pullback β (H^(-3 : ℤ) * ∏ i, E i) =
        H'^(-3 : ℤ) * ∏ i, LineBundleClass.pullback β (E i) := by
      rw [LineBundleClass.pullback_mul,LineBundleClass.pullback_zpow,hPullProd]
    have hKY' : mk (Y.canonicalBundle k 2) = H^(-3 : ℤ) * ∏ i, E i := hKY
    refine ⟨smX,?_⟩
    calc
      mk (X.canonicalBundle k 2) =
          LineBundleClass.pullback β (mk (Y.canonicalBundle k 2)) * ∏ j, A j := hKX
      _ = LineBundleClass.pullback β (H^(-3 : ℤ) * ∏ i, E i) * ∏ j, A j :=
        congrArg (fun V => LineBundleClass.pullback β V * ∏ j, A j) hKY'
      _ = (H'^(-3 : ℤ) * ∏ i, LineBundleClass.pullback β (E i)) * ∏ j, A j :=
        congrArg (fun V => V * ∏ j, A j) hPull
      _ = H'^(-3 : ℤ) * ∏ i, E' i := by
        rw [Fin.prod_univ_add]
        simp only [E',Fin.addCases_left,Fin.addCases_right]
        ac_rfl

end
end BiranII.JointOrdinary
