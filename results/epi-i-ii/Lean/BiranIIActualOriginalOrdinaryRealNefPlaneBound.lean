import BiranIIOriginalFixedPlaneDegreeGrowth
import BiranIIActualNativeRealNefTotalTransformNegativeHZero
import BiranIIActualOriginalOrdinaryTotalTransformHZero
import BiranIIActualOriginalMarkedTotalTransformChi
import EPIPaperIOriginalLabelledPointDisjointness

/-! Corollary 4.7, actual plane component degree bound on the same
original finite ordinary marking. The actual total-transform roster
is supplied by the already verified ordinary batch construction.
The upper bound combines genuine native real nefness with the
previously checked native H0 readback of those exact marked jets. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open EPI.Incidence.Coble.GeometricNef
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.OriginalLabelledPointDisjointness
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open BiranII.OriginalFiniteCanonicalFirstSignedClass
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem roster_reindex
    {k : Type u} [Field k] {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {s r : ℕ}
    (e : s = r) {T : OriginalMarkedPlaneTower k X π s}
    {H : LineBundleClass X} {E : Fin s → LineBundleClass X}
    (h : OriginalMarkedTotalTransformRoster k T H E) :
    ∃ T' : OriginalMarkedPlaneTower k X π r,
      OriginalMarkedTotalTransformRoster k T' H (fun i => E (Fin.cast e.symm i)) := by
  subst r
  exact ⟨T,by simpa using h⟩

theorem actual_original_ordinary_plane_total_transform_roster
    {k : Type u} [Field k] {s : ℕ}
    (p : Fin s → k × k) (hp : Function.Injective p) :
    let I := originalFiniteProjectiveCenter p
    let X := I.blowup
    let β := I.blowupToBase
    ∃ hCart : ∀ i, ((originalPointX₀ (p i).1 (p i).2).ker.comap β).IsEffectiveCartier,
      let H := LineBundleClass.pullback β (originalPlaneHyperplaneClass k)
      let E (i : Fin s) : LineBundleClass X := (mk (hCart i).toInvertibleSheaf)⁻¹
      ∃ T : OriginalMarkedPlaneTower k X (β ≫ Proj.toSpecCoeff (grade k)) s,
        OriginalMarkedTotalTransformRoster k T H E := by
  classical
  intro I X β
  let π₀ := Proj.toSpecCoeff (grade k)
  let mP (i : Fin s) := originalPointX₀ (p i).1 (p i).2
  have hBase (i : Fin s) : mP i ≫ π₀ = 𝟙 (Spec (.of k)) :=
    originalPointX₀_over_coefficients (p i).1 (p i).2
  have hDistinct : Function.Injective (fun i => mP i (⊥ : PrimeSpectrum k)) := by
    intro i j h
    exact hp (original_point_eq_forces_coordinates (p i).1 (p i).2 (p j).1 (p j).2
      (⊥ : PrimeSpectrum k) (⊥ : PrimeSpectrum k) h)
  have hFC := actual_original_finite_canonical_first_signed_class p hp (fun _ => 0) 0
  dsimp only [FirstClass] at hFC
  obtain ⟨_hD,_hQ,hCart,_hClass⟩ := hFC
  let H := LineBundleClass.pullback β (originalPlaneHyperplaneClass k)
  let E (i : Fin s) : LineBundleClass X := (mk (hCart i).toInvertibleSheaf)⁻¹
  let T₀ : OriginalMarkedPlaneTower k X (β ≫ π₀) (0+s) :=
    OriginalMarkedPlaneTower.step (OriginalMarkedPlaneTower.base (k := k)) mP hBase hDistinct
  let E₀ : Fin (0+s) → LineBundleClass X :=
    Fin.addCases (fun i : Fin 0 => LineBundleClass.pullback β (Fin.elim0 i)) E
  have hR₀ : OriginalMarkedTotalTransformRoster k T₀ H E₀ :=
    OriginalMarkedTotalTransformRoster.step (OriginalMarkedTotalTransformRoster.base (k := k)) hCart
  obtain ⟨T,hR⟩ := roster_reindex (Nat.zero_add s) hR₀
  have hEin : (fun i : Fin s => E₀ (Fin.cast (Nat.zero_add s).symm i)) = E := by
    funext i
    have h : Fin.cast (Nat.zero_add s).symm i = Fin.natAdd 0 i := by
      apply Fin.ext
      simp
    rw [h]
    exact Fin.addCases_right i
  rw [hEin] at hR
  exact ⟨hCart,T,hR⟩

theorem actual_original_ordinary_real_nef_planeDim_bound
    {k : Type u} [Field k] {s : ℕ}
    (p : Fin s → k × k) (hp : Function.Injective p)
    (hCart : ∀ i, ((originalPointX₀ (p i).1 (p i).2).ker.comap
      (originalFiniteProjectiveCenter p).blowupToBase).IsEffectiveCartier) :
    let I := originalFiniteProjectiveCenter p
    let X := I.blowup
    let β := I.blowupToBase
    let _ : X.Over (Spec (.of k)) := ⟨β ≫ Proj.toSpecCoeff (grade k)⟩
    ∀ (hInt : IsIntegral X) (hNoeth : AlgebraicGeometry.IsNoetherian X)
      (hProj : X.IsProjectiveOver k)
      (hFact : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)),
      let _ : IsIntegral X := hInt
      let _ : AlgebraicGeometry.IsNoetherian X := hNoeth
      let _ : X.IsProjectiveOver k := hProj
      let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
      let H := LineBundleClass.pullback β (originalPlaneHyperplaneClass k)
      let E (i : Fin s) : LineBundleClass X := (mk (hCart i).toInvertibleSheaf)⁻¹
      OriginalTotalTransformBasisInput k (β ≫ Proj.toSpecCoeff (grade k)) s H E →
      ∀ (hDim : topologicalKrullDim X ≤ 2) (w : Fin s → ℝ),
        (∀ η : CodimensionOnePoint X, 0 ≤ (classIntersectionForm k hDim).baseChange ℝ
          ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-w i) ⊗ₜ[ℤ] Additive.ofMul (E i))
          ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) →
        ∀ (d j : ℕ) (m : Fin s → ℕ),
          (d : ℝ)-∑ i,w i*(m i : ℝ) < (j : ℝ) →
          BiranII.planeDim m p (d+1) ≤ j*(d+1) := by
  classical
  intro I X β overX hInt hNoeth hProj hFact intX noethX projX factX H E hBasis hDim w hN d j m hNeg
  let _ : X.Over (Spec (.of k)) := overX
  let _ : IsIntegral X := intX
  let _ : AlgebraicGeometry.IsNoetherian X := noethX
  let _ : X.IsProjectiveOver k := projX
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := factX
  let a := d+1-j
  have ha : BiranII.planeDim m p a = 0 := by
    by_cases h0 : a = 0
    · rw [h0,BiranII.space_empty]
      intro x y _
      funext i
      exact Fin.elim0 i
    · let e := a-1
      have he : e+1=a := by dsimp [e]; omega
      have hej : e+j=d := by
        have haa : a=d+1-j := rfl
        omega
      have heR : (e : ℝ)+(j : ℝ)=(d : ℝ) := by exact_mod_cast hej
      have hn : ((e : ℤ) : ℝ)-∑ i,w i*((m i : ℤ) : ℝ) < 0 := by
        simp only [Int.cast_natCast]
        linarith only [heR,hNeg]
      have hbasis : OriginalTotalTransformBasisInput k (X ↘ Spec (.of k)) s H E := hBasis
      have hz := actual_native_real_nef_total_transform_negative_hZero
        H E hbasis hDim w hN (e : ℤ) (fun i => (m i : ℤ)) hn
      have hRead : betti k (H^(e : ℤ) * ∏ i,E i ^ (-(m i : ℤ))) 0 =
          BiranII.planeDim m p (e+1) :=
        actual_original_ordinary_total_transform_hZero_planeDim p hp hCart e m
      rw [hRead,he] at hz
      exact hz
  have hab : a ≤ d+1 := by dsimp [a]; omega
  have hb := BiranII.actual_fixed_planeDim_degree_growth_bound m p a (d+1) hab
  rw [ha,zero_add] at hb
  exact hb.trans (Nat.mul_le_mul_right (d+1) (by dsimp [a]; omega))

end
end BiranII.JointOrdinary
