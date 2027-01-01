import BiranIIActualOriginalTotalTransformPairingRR
import BiranIIActualNativeRealNefSectionNonnegative

/-! Paper II Corollary 4.7: evaluate the real native nef functional on
an arbitrary signed integral total transform, and hence give genuine
H⁰=0 when its real intersection is negative. The basis input is the
already proved actual native basis of the fixed marked plane tower.
This exposes the real bilinear calculation used inside Lemma 4.4. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open EPI.Incidence.Coble.GeometricNef
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_total_transform_real_pairing
    {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsIntegral X] [X.IsProjectiveOver k]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (H : LineBundleClass X) {n : ℕ} (E : Fin n → LineBundleClass X)
    (hBasis : OriginalTotalTransformBasisInput k (X ↘ Spec (.of k)) n H E)
    (hDim : topologicalKrullDim X ≤ 2)
    (w : Fin n → ℝ) (a : ℤ) (b : Fin n → ℤ) :
    let N : ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
      (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-w i) ⊗ₜ[ℤ] Additive.ofMul (E i)
    let D : LineBundleClass X := H^a * ∏ i,E i ^ (-b i)
    (classIntersectionForm k hDim).baseChange ℝ N
      ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul D) =
      (a : ℝ) - ∑ i,w i*(b i : ℝ) := by
  classical
  intro N C
  let D (d : ℤ) (m : Fin n → ℤ) : LineBundleClass X := H^d * ∏ i, E i ^ (-m i)
  let B := (classIntersectionForm k hDim).baseChange ℝ
  obtain ⟨_hBij,hPair,_hRR⟩ :=
    actual_original_total_transform_pairing_rr (X ↘ Spec (.of k)) H E hBasis
  have hPair' (d d' : ℤ) (v v' : Fin n → ℤ) :
      classIntersectionNumber k X (D d v) (D d' v') = d*d' - ∑ i, v i*v' i :=
    hPair d d' v v'
  have hOne : D 1 (fun _ => 0) = H := by simp [D]
  have hH : classIntersectionNumber k X H C = a := by
    have h := hPair' 1 a (fun _ => 0) b
    rw [hOne] at h
    simpa using h
  have hE (i : Fin n) : classIntersectionNumber k X (E i) C = b i := by
    let v (j : Fin n) : ℤ := if j=i then -1 else 0
    have hProd : (∏ j, E j ^ (-v j)) = E i := by
      rw [Finset.prod_eq_single i]
      · simp [v]
      · intro j _ hne
        simp [v,hne]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    have hUnit : D 0 v = E i := by
      change H ^ (0 : ℤ) * (∏ j, E j ^ (-v j)) = E i
      rw [zpow_zero,one_mul,hProd]
    have hSum : (∑ j, v j*b j) = -(b i) := by
      rw [Finset.sum_eq_single i]
      · simp [v]
      · intro j _ hne
        simp [v,hne]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    have h := hPair' 0 a v b
    rw [hUnit,hSum] at h
    simpa using h
  let W : ℝ ⊗[ℤ] Additive (LineBundleClass X) := (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul C
  let f := B.flip W
  have hEval (r : ℝ) (M : LineBundleClass X) :
      f (r ⊗ₜ[ℤ] Additive.ofMul M) = r*(classIntersectionNumber k X M C : ℝ) := by
    change ((classIntersectionForm k hDim).baseChange ℝ)
      (r ⊗ₜ[ℤ] Additive.ofMul M)
      ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul C) = _
    rw [LinearMap.BilinForm.baseChange_tmul,classIntersectionForm_apply]
    simp only [mul_one,zsmul_eq_mul]
    exact mul_comm _ _
  change f ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul H +
    ∑ i, (-w i) ⊗ₜ[ℤ] Additive.ofMul (E i)) = _
  have hFSum : (∑ i, f ((-w i) ⊗ₜ[ℤ] Additive.ofMul (E i))) =
      ∑ i, (-w i)*(b i : ℝ) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hEval,hE]
  rw [map_add,map_sum,hFSum,hEval,hH]
  simp only [one_mul,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem actual_native_real_nef_total_transform_negative_hZero
    {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsIntegral X] [IsNoetherian X] [X.IsProjectiveOver k]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (H : LineBundleClass X) {n : ℕ} (E : Fin n → LineBundleClass X)
    (hBasis : OriginalTotalTransformBasisInput k (X ↘ Spec (.of k)) n H E)
    (hDim : topologicalKrullDim X ≤ 2) (w : Fin n → ℝ)
    (hN : ∀ η : CodimensionOnePoint X, 0 ≤
      (classIntersectionForm k hDim).baseChange ℝ
        ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-w i) ⊗ₜ[ℤ] Additive.ofMul (E i))
        ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η)))
    (a : ℤ) (b : Fin n → ℤ) (hNeg : (a : ℝ) - ∑ i,w i*(b i : ℝ) < 0) :
    betti k (H^a * ∏ i,E i ^ (-b i)) 0 = 0 := by
  by_contra h0
  have h := actual_native_real_nef_section_nonnegative k hDim
    ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-w i) ⊗ₜ[ℤ] Additive.ofMul (E i))
    hN (H^a * ∏ i,E i ^ (-b i)) (Nat.pos_of_ne_zero h0)
  have he := actual_native_total_transform_real_pairing H E hBasis hDim w a b
  change (classIntersectionForm k hDim).baseChange ℝ
    ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-w i) ⊗ₜ[ℤ] Additive.ofMul (E i))
    ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (H^a * ∏ i,E i ^ (-b i))) =
    (a : ℝ) - ∑ i,w i*(b i : ℝ) at he
  rw [he] at h
  exact (not_lt_of_ge h) hNeg

end
end BiranII.JointOrdinary
