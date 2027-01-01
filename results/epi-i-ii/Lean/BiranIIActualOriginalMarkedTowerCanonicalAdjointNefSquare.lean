import BiranIIActualOriginalMarkedTowerCanonicalClass
import BiranIIActualOriginalMarkedTowerShiftedAdjointNefSquare
import BiranIIActualOriginalMarkedTowerShiftedAdjointPositiveSquare
import BiranIINativeClosedIntegralCurvePrimeNef

/-! Paper II Lemma 10.2, actual upper adjoint on the same arbitrary
finite marked plane tower. Use the actual canonical determinant line,
not only its shifted coordinate expression. The real nef endpoint and
the strict upper cutoff give an actual invertible adjoint whose native
prime and all closed integral curve intersections are nonnegative,
with its exact positive square. The original D is genuinely isomorphic
to omega tensor this adjoint. No KV or section-growth theorem assumed. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_original_marked_tower_canonical_adjoint_nef_square
    {k : Type u} [Field k] {X : Scheme.{u}} {π : X ⟶ Spec (.of k)}
    {n : ℕ} {T : OriginalMarkedPlaneTower k X π n}
    {H : LineBundleClass X} {E : Fin n → LineBundleClass X}
    (hRoster : OriginalMarkedTotalTransformRoster k T H E)
    (hBasis : OriginalTotalTransformBasisInput k π n H E)
    (a : Fin n → ℕ) (d : ℕ) (L : InvertibleSheaf X)
    (hL : mk L = H^(d : ℤ) * ∏ i, E i ^ (-(a i : ℤ))) :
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
    let hdim : topologicalKrullDim X = 2 :=
      topologicalKrullDim_eq_of_smoothOfRelativeDimension π (n := 2)
    let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)) := hBasis.2.2.1
    let ω : InvertibleSheaf X := X.canonicalBundle k 2
    let A : InvertibleSheaf X := InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual ω)
    let b : Fin n → ℤ := fun i => (a i : ℤ)+1
    let R₁ := Real.sqrt (∑ i, (b i : ℝ)^2)
    let N₁ : ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
      R₁ ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-(b i : ℝ)) ⊗ₜ[ℤ] Additive.ofMul (E i)
    mk ω = H^(-3 : ℤ) * ∏ i, E i ∧
    mk A = H^((d : ℤ)+3) * ∏ i, E i ^ (-b i) ∧
    Nonempty ((InvertibleSheaf.tensorProduct ω A).obj ≅ L.obj) ∧
    ((∀ η : CodimensionOnePoint X, 0 ≤ ((classIntersectionForm k hdim.le).baseChange ℝ) N₁
        ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) →
      ⌊R₁⌋-2 ≤ (d : ℤ) →
      (∀ η : CodimensionOnePoint X, 0 ≤ classIntersectionNumber k X (mk A) (primeDivisorClass η)) ∧
      classIntersectionNumber k X (mk A) (mk A) = ((d : ℤ)+3)^2 - ∑ i, (b i)^2 ∧
      0 < classIntersectionNumber k X (mk A) (mk A) ∧
      ∀ {C : Scheme.{u}} [C.Over (Spec (.of k))] [IsIntegral C]
        (i : C ⟶ X) [IsClosedImmersion i],
        C ↘ Spec (.of k) = i ≫ X ↘ Spec (.of k) →
        topologicalKrullDim C = 1 → 0 ≤ LineBundleClass.intersectionNumber k i (mk A)) := by
  classical
  intro overX hInt hProper hSmooth hSm hProj hNoeth hFact hdim hSmoothOver ω A b R₁ N₁
  let _ : X.Over (Spec (.of k)) := overX
  let _ : IsIntegral X := hInt
  let _ : IsProper π := hProper
  let _ : SmoothOfRelativeDimension 2 π := hSmooth
  let _ : Smooth π := hSm
  let _ : X.IsProjectiveOver k := hProj
  let _ : IsNoetherian X := hNoeth
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
  let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)) := hSmoothOver
  obtain ⟨_sm,hK⟩ := actual_original_marked_tower_canonical_class hRoster
  have hCanonical : mk ω = H^(-3 : ℤ) * ∏ i, E i := by
    change mk (X.canonicalBundle k 2) = H^(-3 : ℤ) * ∏ i, E i
    exact hK
  have hInvK : (mk ω)⁻¹ = H^(3:ℤ) * ∏ i, E i ^(-1:ℤ) := by
    rw [hCanonical]
    simp only [mul_inv_rev, ← zpow_neg, neg_neg, ← Finset.prod_inv_distrib,zpow_neg_one]
    ac_rfl
  have hNeg (i : Fin n) : -b i = -(a i : ℤ) + (-1:ℤ) := by
    dsimp only [b]
    ring
  have hAdj : mk A = H^((d : ℤ)+3) * ∏ i, E i ^ (-b i) := by
    change mk (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual ω)) = _
    rw [mk_tensorProduct,← inv_mk,hL,hInvK]
    simp only [hNeg,zpow_add,Finset.prod_mul_distrib]
    ac_rfl
  have hTensor : mk (InvertibleSheaf.tensorProduct ω A) = mk L := by
    calc
      _ = mk ω * (mk L * (mk ω)⁻¹) := by
        simp only [A,mk_tensorProduct,← inv_mk]
      _ = mk L * (mk ω * (mk ω)⁻¹) := mul_left_comm _ _ _
      _ = mk L := by rw [mul_inv_cancel,mul_one]
  refine ⟨hCanonical,hAdj,LineBundleClass.mk_eq_mk_iff.mp hTensor,?_⟩
  intro hNef hFloor
  obtain ⟨hN,hPos⟩ :=
    actual_original_marked_tower_shifted_adjoint_nef_square hRoster hBasis a d hNef hFloor
  have hPrime (η : CodimensionOnePoint X) :
      0 ≤ classIntersectionNumber k X (mk A) (primeDivisorClass η) := by
    rw [hAdj]
    exact hN η
  have hSquare : classIntersectionNumber k X (mk A) (mk A) =
      ((d : ℤ)+3)^2 - ∑ i, (b i)^2 := by
    rw [hAdj]
    exact (actual_original_marked_tower_shifted_adjoint_positive_square
      hRoster hBasis a d hFloor).1
  have hPositive : 0 < classIntersectionNumber k X (mk A) (mk A) := by
    rw [hAdj]
    exact hPos
  refine ⟨hPrime,hSquare,hPositive,?_⟩
  apply (BiranII.NativeClosedIntegralCurvePrimeNef.actual_native_real_prime_nef_iff_closed_integral_curve_degree
    k hdim (mk A)).mp
  intro η
  have hReal :
      (classIntersectionForm k hdim.le).baseChange ℝ
        ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (mk A))
        ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η)) =
        (classIntersectionNumber k X (mk A) (primeDivisorClass η):ℝ) := by
    rw [LinearMap.BilinForm.baseChange_tmul,classIntersectionForm_apply]
    simp [zsmul_eq_mul]
  rw [hReal]
  exact_mod_cast hPrime η

end
end BiranII.JointOrdinary
