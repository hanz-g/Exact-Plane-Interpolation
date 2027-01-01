import BiranIIActualOriginalOrdinaryRealNefPlaneBound
import BiranIIActualOriginalPropositionFourThree
import BiranIIActualOriginalLemmaFourFour
import BiranIIOriginalSubquadraticPlaneNormalized

/-! The componentwise actual native equivalence in Corollary 4.7.
On the fixed ordinary marked plane, use original Prop. 4.3 for
necessity and the actual nef degree bound for sufficiency. The
physical field, all original marks, and all native Chow tests are
unchanged. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open EPI.Incidence.Coble.GeometricNef
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open Filter Topology
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_ordinary_plane_subquadratic_nef_iff
    {k : Type u} [Field k] {s : ℕ}
    (p : Fin s → k × k) (hp : Function.Injective p) :
    let I := originalFiniteProjectiveCenter p
    let X := I.blowup
    let β := I.blowupToBase
    let _ : X.Over (Spec (.of k)) := ⟨β ≫ Proj.toSpecCoeff (grade k)⟩
    ∃ (hCart : ∀ i, ((originalPointX₀ (p i).1 (p i).2).ker.comap β).IsEffectiveCartier)
      (hInt : IsIntegral X) (hNoeth : AlgebraicGeometry.IsNoetherian X)
      (hProj : X.IsProjectiveOver k)
      (hFact : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
      (hDim : topologicalKrullDim X ≤ 2),
      let _ : IsIntegral X := hInt
      let _ : AlgebraicGeometry.IsNoetherian X := hNoeth
      let _ : X.IsProjectiveOver k := hProj
      let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
      let H := LineBundleClass.pullback β (originalPlaneHyperplaneClass k)
      let E (i : Fin s) : LineBundleClass X := (mk (hCart i).toInvertibleSheaf)⁻¹
      ∀ (w : Fin s → ℝ) (R : ℕ → ℝ) (d : ℕ → ℕ) (m : ℕ → Fin s → ℕ),
        Tendsto R atTop atTop →
        Tendsto (fun j => (d j : ℝ)/R j) atTop (𝓝 1) →
        (∀ i, Tendsto (fun j => (m j i : ℝ)/R j) atTop (𝓝 (w i))) →
        (∑ i,w i^2)=1 →
        (Tendsto (fun j => (planeDim (m j) p (d j+1) : ℝ)/(R j)^2) atTop (𝓝 0) ↔
          ∀ η : CodimensionOnePoint X, 0 ≤ (classIntersectionForm k hDim).baseChange ℝ
            ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-w i) ⊗ₜ[ℤ] Additive.ofMul (E i))
            ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) := by
  classical
  intro I X β ov
  let _ : X.Over (Spec (.of k)) := ov
  obtain ⟨hCart,T,hR⟩ := actual_original_ordinary_plane_total_transform_roster p hp
  obtain ⟨hInt,hNoeth,hProj,hFact,hDim,_hRational,_hPatch⟩ := actual_original_lemma_four_four hR
  let _ : IsIntegral X := hInt
  let _ : AlgebraicGeometry.IsNoetherian X := hNoeth
  let _ : X.IsProjectiveOver k := hProj
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
  obtain ⟨hBasis,_⟩ := actual_original_marked_total_transform_roster_chi hR
  refine ⟨hCart,hInt,hNoeth,hProj,hFact,hDim,?_⟩
  intro intX noethX projX factX H E w R d m hRSeq hd hm hUnit
  let N : ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
    (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-w i) ⊗ₜ[ℤ] Additive.ofMul (E i)
  refine ⟨?_,?_⟩
  · intro hZero
    by_contra hN
    have hNonNef : ¬ ∀ η : CodimensionOnePoint X, 0 ≤ (classIntersectionForm k hDim).baseChange ℝ N
        ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η)) := hN
    let dd (j : ℕ) : ℤ := d j
    let mm (j : ℕ) (i : Fin s) : ℤ := m j i
    have hd' : Tendsto (fun j => (dd j : ℝ)/R j) atTop (𝓝 1) := by
      simpa only [dd,Int.cast_natCast] using hd
    have hm' (i : Fin s) : Tendsto (fun j => (mm j i : ℝ)/R j) atTop (𝓝 (w i)) := by
      simpa only [mm,Int.cast_natCast] using hm i
    have hOb : OriginalMarkedQuadraticObstructionCondition k hDim H E :=
      actual_original_quadratic_obstruction_on_total_transform_basis
        (X ↘ Spec (.of k)) H E hBasis hProj hDim
    unfold OriginalMarkedQuadraticObstructionCondition at hOb
    obtain ⟨ε,hε,hGap⟩ := hOb R dd mm w hRSeq hd' hm' hUnit hNonNef
    have hImpossible : ∀ᶠ _j in (atTop : Filter ℕ), False := by
      filter_upwards [hGap,hRSeq.eventually (eventually_gt_atTop 0),
        hZero.eventually (eventually_lt_nhds hε)] with j hj hjR hjSmall
      have h0 : betti k (H ^ dd j * ∏ i,E i ^ (-mm j i)) 0 = planeDim (m j) p (d j+1) :=
        actual_original_ordinary_total_transform_hZero_planeDim p hp hCart (d j) (m j)
      have hLow : ε*(R j)^2 ≤ (planeDim (m j) p (d j+1) : ℝ) := by
        have h := hj.trans (sub_le_self _ (le_max_right _ _))
        rw [h0] at h
        exact h
      exact (not_lt_of_ge ((le_div_iff₀ (sq_pos_of_pos hjR)).mpr hLow)) hjSmall
    exact hImpossible.exists.elim (fun _ h => h)
  · intro hN
    have hN' : ∀ η : CodimensionOnePoint X, 0 ≤ (classIntersectionForm k hDim).baseChange ℝ N
        ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η)) := hN
    exact BiranII.original_planeDim_subquadratic_from_real_degree_bound p w hUnit
      (actual_original_ordinary_real_nef_planeDim_bound p hp hCart hInt hNoeth hProj hFact hBasis hDim w hN')
      R d m hRSeq hd hm

end
end BiranII.JointOrdinary
