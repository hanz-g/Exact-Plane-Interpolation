import BiranIINativeRealPicardCurveReadback

/-! Original II Prop2.1 real extension of the actual integral curve
specialization cycle. The strict geometric specialization theorem
already fixes the same central integral curves and positive integer
multiplicities before every line class. Extend its native integral
intersection equality to the entire real Picard tensor, not only
finite selected numerical atom lists. -/
namespace BiranII.NativeRealCycleConservation
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeRealPicardCurveReadback
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_real_cycle_conservation
    (K k : Type u) [Field K] [Field k]
    {Cη X : Scheme.{u}}
    [Cη.Over (Spec (.of K))] [IsIntegral Cη]
    [IsProper (Cη ↘ Spec (.of K))] [RelativeDimensionLE 1 (Cη ↘ Spec (.of K))]
    (fη : Cη ⟶ X)
    {ι : Type v} [Fintype ι] (C : ι → Scheme.{u})
    [∀ a, (C a).Over (Spec (.of k))] [∀ a, IsIntegral (C a)]
    [∀ a, IsProper (C a ↘ Spec (.of k))]
    [∀ a, RelativeDimensionLE 1 (C a ↘ Spec (.of k))]
    (f : ∀ a, C a ⟶ X) (m : ι → ℕ)
    (hIntegral : ∀ B : LineBundleClass X, intersectionNumber K fη B =
      ∑ a, (m a : ℤ) * intersectionNumber k (f a) B)
    (D : NativeRealPic X) :
    nativeRealCurveDegree K fη D =
      ∑ a, (m a : ℝ) * nativeRealCurveDegree k (f a) D := by
  classical
  have hLin : nativeRealCurveDegree K fη =
      ∑ a, (m a : ℝ) • nativeRealCurveDegree k (f a) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r x
    change nativeRealCurveDegree K fη (r ⊗ₜ[ℤ] Additive.ofMul x.toMul) =
      (∑ a, (m a : ℝ) • nativeRealCurveDegree k (f a)) (r ⊗ₜ[ℤ] Additive.ofMul x.toMul)
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply,smul_eq_mul,actual_native_real_curve_degree_tmul]
    have hR : (intersectionNumber K fη x.toMul : ℝ) =
        ∑ a, (m a : ℝ) * (intersectionNumber k (f a) x.toMul : ℝ) := by
      exact_mod_cast hIntegral x.toMul
    rw [hR,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  calc
    _ = (∑ a, (m a : ℝ) • nativeRealCurveDegree k (f a)) D :=
      congrArg (fun F : NativeRealPic X →ₗ[ℝ] ℝ => F D) hLin
    _ = _ := by simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem actual_native_real_cycle_nonnegative_and_detector
    (K k : Type u) [Field K] [Field k]
    {Cη X : Scheme.{u}}
    [Cη.Over (Spec (.of K))] [IsIntegral Cη]
    [IsProper (Cη ↘ Spec (.of K))] [RelativeDimensionLE 1 (Cη ↘ Spec (.of K))]
    (fη : Cη ⟶ X)
    {ι : Type v} [Fintype ι] (C : ι → Scheme.{u})
    [∀ a, (C a).Over (Spec (.of k))] [∀ a, IsIntegral (C a)]
    [∀ a, IsProper (C a ↘ Spec (.of k))]
    [∀ a, RelativeDimensionLE 1 (C a ↘ Spec (.of k))]
    (f : ∀ a, C a ⟶ X) (m : ι → ℕ)
    (hIntegral : ∀ B : LineBundleClass X, intersectionNumber K fη B =
      ∑ a, (m a : ℤ) * intersectionNumber k (f a) B)
    (hm : ∀ a, 0 < m a) (D : NativeRealPic X)
    (hD : ∀ a, 0 ≤ nativeRealCurveDegree k (f a) D) :
    0 ≤ nativeRealCurveDegree K fη D ∧
      (nativeRealCurveDegree K fη D = 0 →
        (∀ a, nativeRealCurveDegree k (f a) D = 0) ∧
        ∀ E : NativeRealPic X,
          (∀ a, nativeRealCurveDegree k (f a) D = 0 →
            nativeRealCurveDegree k (f a) E = 0) →
          nativeRealCurveDegree K fη E = 0) := by
  have hCon (A : NativeRealPic X) :
      nativeRealCurveDegree K fη A =
        ∑ a, (m a : ℝ) * nativeRealCurveDegree k (f a) A :=
    actual_native_real_cycle_conservation K k fη C f m hIntegral A
  have hNN (a : ι) : 0 ≤ (m a : ℝ) * nativeRealCurveDegree k (f a) D :=
    mul_nonneg (Nat.cast_nonneg _) (hD a)
  have hNonneg : 0 ≤ nativeRealCurveDegree K fη D := by
    rw [hCon D]
    exact Finset.sum_nonneg (fun a _ => hNN a)
  refine ⟨hNonneg,?_⟩
  intro h0
  have hSum : (∑ a, (m a : ℝ) * nativeRealCurveDegree k (f a) D) = 0 :=
    (hCon D).symm.trans h0
  have hZero (a : ι) : nativeRealCurveDegree k (f a) D = 0 := by
    have hLe : (m a : ℝ) * nativeRealCurveDegree k (f a) D ≤
        ∑ b, (m b : ℝ) * nativeRealCurveDegree k (f b) D :=
      Finset.single_le_sum (fun b _ => hNN b) (Finset.mem_univ a)
    rw [hSum] at hLe
    have hTerm : (m a : ℝ) * nativeRealCurveDegree k (f a) D = 0 :=
      le_antisymm hLe (hNN a)
    have hp : 0 < (m a : ℝ) := by exact_mod_cast hm a
    exact (mul_eq_zero.mp hTerm).resolve_left (ne_of_gt hp)
  refine ⟨hZero,?_⟩
  intro E hDetect
  rw [hCon E]
  exact Finset.sum_eq_zero (fun a _ => by rw [hDetect a (hZero a),mul_zero])

end
end BiranII.NativeRealCycleConservation
