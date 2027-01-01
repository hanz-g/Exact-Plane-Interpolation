import BiranIIActualOriginalMarkedTowerSpecialEstimateOfUpperHOne
import BiranIIActualOriginalFiniteMarkedTowerTotalTransforms
import BiranIIActualOriginalMarkedTowerCanonicalAdjointNefSquare
import BiranIIActualOriginalMarkedTowerHyperplanePrimeNonnegative
import EPIPaperICommonAdjointPlaneInputs094

/-! II 10.2. No vanishing hypothesis. The class of the given adjoint and
the entire total-transform roster are used on the original tower. -/

namespace BiranII.V094NativePlaneEndpoint
open BiranII.JointOrdinary EPI.Incidence.Adjoint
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
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_plane_marked_tower_endpoint_any_characteristic
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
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
    max (t-R₀) (t+(n:ℝ)-R₁)/2 ≤ (t+(n:ℝ)-R₀)/2 := by
  classical
  intro hBasis overX hInt hProper hSmooth hSm hProj hNoeth hFact hDim R₀ R₁ t N₀ N₁ D
  let _ : X.Over (Spec (.of k)) := overX
  let _ : IsIntegral X := hInt
  let _ : IsProper π := hProper
  let _ : SmoothOfRelativeDimension 2 π := hSmooth
  let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)) := hSmooth
  let _ : Smooth π := hSm
  let _ : X.IsProjectiveOver k := hProj
  let _ : AlgebraicGeometry.IsNoetherian X := hNoeth
  let _ : ∀ z : X, UniqueFactorizationMonoid (X.presheaf.stalk z) := hFact
  refine BiranII.JointOrdinary.actual_original_marked_tower_special_estimate_of_upper_hOne hRoster a ?_
  intro hN e he L hL
  let K : InvertibleSheaf X := X.canonicalBundle k 2
  let A : InvertibleSheaf X := InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual K)
  obtain ⟨hK,_,hIso,hAdj⟩ :=
    actual_original_marked_tower_canonical_adjoint_nef_square hRoster hBasis a e L hL
  obtain ⟨hPrime,_,hPos,_⟩ := hAdj
    (by simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using hN)
    (by simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using he)
  have dim : topologicalKrullDim X = 2 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension π (n := 2)
  obtain ⟨bij,gram,_⟩ := actual_original_total_transform_pairing_rr π H E hBasis
  have gen (V : LineBundleClass X) : ∃ d m, V = planeD H E d m := by
    obtain ⟨⟨d,m⟩,e⟩ := bij.surjective V
    exact ⟨d,m,e.symm⟩
  have hf := actual_original_marked_tower_total_hyperplane_prime_nonnegative hDim hRoster
  have test := plane_test dim H E (mk K) hK gen gram hf
  have two : betti k (1 : LineBundleClass X) 2 = 0 := by
    let V := InvertibleSheaf.trivial X
    have z := hBasis.2.2.2.2.2.2.2.2.2 0 (by norm_num) 0 V
      (by simp [V,LineBundleClass.mk_trivial])
    rw [← LineBundleClass.mk_trivial,betti_mk]
    exact Module.finrank_zero_of_subsingleton
  have R := plane_data dim H E (mk K) hK gen gram
    (actual_original_marked_total_transform_rr_explicit hRoster) two
  have eq : mk L = mk K * mk A := by
    rw [← LineBundleClass.mk_tensorProduct]
    exact (mk_eq_mk_iff.mpr hIso).symm
  exact adjoint_line dim R H test L (mk A) eq hPrime hPos

theorem actual_original_plane_marked_tower_endpoint_of_tower_any_characteristic
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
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
    max (t-R₀) (t+(n:ℝ)-R₁)/2 ≤ (t+(n:ℝ)-R₀)/2 := by
  obtain ⟨H,E,hRoster,_⟩ := actual_original_finite_marked_tower_total_transforms T
  exact ⟨H,E,hRoster,actual_original_plane_marked_tower_endpoint_any_characteristic hRoster⟩

/-! Keep the exact original statements available on the manuscript field. -/

theorem actual_original_plane_marked_tower_endpoint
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
    max (t-R₀) (t+(n:ℝ)-R₁)/2 ≤ (t+(n:ℝ)-R₀)/2 := by
  exact BiranII.V094NativePlaneEndpoint.actual_original_plane_marked_tower_endpoint_any_characteristic hRoster a

theorem actual_original_plane_marked_tower_endpoint_of_tower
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
    max (t-R₀) (t+(n:ℝ)-R₁)/2 ≤ (t+(n:ℝ)-R₀)/2 := by
  exact BiranII.V094NativePlaneEndpoint.actual_original_plane_marked_tower_endpoint_of_tower_any_characteristic T

end
end BiranII.V094NativePlaneEndpoint
