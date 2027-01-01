import BiranIIV094NativePlaneEndpointFinal

namespace BiranII.V094NativePlaneEndpoint.Literal
open BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open EPI.Incidence.Coble.GeometricNef
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.CriticalProjectiveX0WeightFrame
open BiranII.OriginalPlaneFixedIdealHomogeneous BiranII.OriginalPlaneLinearInfinity
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

theorem audited_actual_original_plane_marked_tower_endpoint
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{0}}
    {π : X ⟶ Spec (.of k)} {n : ℕ}
    {T : OriginalMarkedPlaneTower k X π n}
    {H : LineBundleClass X} {E : Fin n → LineBundleClass X}
    (hRoster : OriginalMarkedTotalTransformRoster k T H E)
    (a : Fin n → ℕ) :
    let hBasis := (actual_original_marked_total_transform_roster_chi hRoster).1
    let _ : X.Over (Spec (.of k)) := ⟨π⟩
    let _ : IsIntegral X := hBasis.1
    let _ : IsProper π := hBasis.2.1
    let _ : SmoothOfRelativeDimension 2 π := hBasis.2.2.1
    let _ : Smooth π := SmoothOfRelativeDimension.smooth 2 π
    let _ : X.IsProjectiveOver k := hBasis.2.2.2.1
    let _ : IsNoetherian X := isNoetherian_of_finiteType π
    let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := fun x => by
      let _ := isRegularLocalRing_stalk_of_smooth π x
      infer_instance
    let hDim : topologicalKrullDim X ≤ 2 :=
      (topologicalKrullDim_eq_of_smoothOfRelativeDimension π (n := 2)).le
    let R₀ := Real.sqrt (∑ i, (a i:ℝ)^2)
    let R₁ := Real.sqrt (∑ i, ((a i:ℝ)+1)^2)
    let t : ℝ := ∑ i, (a i:ℝ)
    let N₀ : ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
      R₀ ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-(a i:ℝ)) ⊗ₜ[ℤ] Additive.ofMul (E i)
    let N₁ : ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
      R₁ ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-((a i:ℝ)+1)) ⊗ₜ[ℤ] Additive.ofMul (E i)
    let D (e : ℕ) : LineBundleClass X :=
      H^(e : ℤ) * ∏ i, E i ^ (-(a i : ℤ))
    0 < R₀ →
    (∀ η : CodimensionOnePoint X, 0 ≤ (classIntersectionForm k hDim).baseChange ℝ N₀
      ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) →
    (∀ η : CodimensionOnePoint X, 0 ≤ (classIntersectionForm k hDim).baseChange ℝ N₁
      ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) →
    ∀ (d : ℕ), 0 < betti k (D d) 0 → 0 < betti k (D d) 1 →
    2*(betti k (D d) 0 : ℝ) - (LineBundleClass.eulerCharBelow k (D d) 3 : ℝ) ≤
      max (t-R₀) (t+(n:ℝ)-R₁)/2 ∧
    max (t-R₀) (t+(n:ℝ)-R₁)/2 ≤ (t+(n:ℝ)-R₀)/2 :=
  BiranII.V094NativePlaneEndpoint.actual_original_plane_marked_tower_endpoint hRoster a

theorem audited_actual_original_plane_marked_tower_endpoint_of_tower
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{0}}
    {π : X ⟶ Spec (.of k)} {n : ℕ} (T : OriginalMarkedPlaneTower k X π n) :
    ∃ (H : LineBundleClass X) (E : Fin n → LineBundleClass X)
      (hRoster : OriginalMarkedTotalTransformRoster k T H E), ∀ (a : Fin n → ℕ),
    let hBasis := (actual_original_marked_total_transform_roster_chi hRoster).1
    let _ : X.Over (Spec (.of k)) := ⟨π⟩
    let _ : IsIntegral X := hBasis.1
    let _ : IsProper π := hBasis.2.1
    let _ : SmoothOfRelativeDimension 2 π := hBasis.2.2.1
    let _ : Smooth π := SmoothOfRelativeDimension.smooth 2 π
    let _ : X.IsProjectiveOver k := hBasis.2.2.2.1
    let _ : IsNoetherian X := isNoetherian_of_finiteType π
    let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := fun x => by
      let _ := isRegularLocalRing_stalk_of_smooth π x
      infer_instance
    let hDim : topologicalKrullDim X ≤ 2 :=
      (topologicalKrullDim_eq_of_smoothOfRelativeDimension π (n := 2)).le
    let R₀ := Real.sqrt (∑ i, (a i:ℝ)^2)
    let R₁ := Real.sqrt (∑ i, ((a i:ℝ)+1)^2)
    let t : ℝ := ∑ i, (a i:ℝ)
    let N₀ : ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
      R₀ ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-(a i:ℝ)) ⊗ₜ[ℤ] Additive.ofMul (E i)
    let N₁ : ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
      R₁ ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-((a i:ℝ)+1)) ⊗ₜ[ℤ] Additive.ofMul (E i)
    let D (e : ℕ) : LineBundleClass X :=
      H^(e : ℤ) * ∏ i, E i ^ (-(a i : ℤ))
    0 < R₀ →
    (∀ η : CodimensionOnePoint X, 0 ≤ (classIntersectionForm k hDim).baseChange ℝ N₀
      ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) →
    (∀ η : CodimensionOnePoint X, 0 ≤ (classIntersectionForm k hDim).baseChange ℝ N₁
      ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) →
    ∀ (d : ℕ), 0 < betti k (D d) 0 → 0 < betti k (D d) 1 →
    2*(betti k (D d) 0 : ℝ) - (LineBundleClass.eulerCharBelow k (D d) 3 : ℝ) ≤
      max (t-R₀) (t+(n:ℝ)-R₁)/2 ∧
    max (t-R₀) (t+(n:ℝ)-R₁)/2 ≤ (t+(n:ℝ)-R₀)/2 :=
  BiranII.V094NativePlaneEndpoint.actual_original_plane_marked_tower_endpoint_of_tower T

end
end BiranII.V094NativePlaneEndpoint.Literal
