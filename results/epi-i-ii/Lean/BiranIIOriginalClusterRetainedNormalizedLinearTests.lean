import BiranIIOriginalClusterRetainedRealLinearTests

/-! The exact numerical normalization used by the original retained
nef equivalence. It is the converse to the already strict arithmetic
reduction, using the same retained subtype and original ordered data. -/
namespace BiranII.OriginalClusterRetainedNefEquivalence
open EPI.Quartet EPI.Quartet.Cluster
open BiranII.OriginalClusterRetainedGeometricNef
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] [CharZero k]
variable {I : Type w} [Fintype I] {J : Type z} [Fintype J]

theorem actual_original_retained_normalized_linear_tests
    (p : I ⊕ J → k × k) (o : J → Cluster k) (keep : J → Bool)
    (n : I → ℕ) (w : J → Orders) (hPl : Criteria.PlaneNef n o w keep p) :
    let Ret := {j : J // keep j = true} × Fin 3
    let aV (i : I ⊕ J) := ((Sum.elim n (fun j => (w j).l) : I ⊕ J → ℕ) i : ℝ)
    let aH (r : Ret) := (originalClusterNearWeight w (r.1.val,r.2) : ℝ)
    let R₀ := Real.sqrt (Criteria.normSq (Criteria.vector n w) : ℝ)
    let _ : DecidableEq (I ⊕ J) := Classical.decEq (I ⊕ J)
    (∀ r : Ret, 0 ≤ aH r) ∧ OriginalRetainedLinearInequalities p o keep R₀ aV aH := by
  classical
  intro Ret aV aH R₀ dec
  let _ : DecidableEq (I ⊕ J) := dec
  refine ⟨fun _ => Nat.cast_nonneg _,?_⟩
  unfold OriginalRetainedLinearInequalities
  refine ⟨?_,?_⟩
  · intro i
    rcases i with b|j
    · change (∑ r : Ret, aH r *
          (if (Sum.inr r.1.val : I ⊕ J)=Sum.inl b then ((1 : ℤ) : ℝ) else 0)) ≤
          (n b : ℝ)
      simp
    · have hB : (∑ r : Ret, aH r *
          (if (Sum.inr r.1.val : I ⊕ J)=Sum.inr j then ((1 : ℤ) : ℝ) else 0)) =
          if keep j = true then (Criteria.near (w j) : ℝ) else 0 := by
        simpa only [Sum.inr.injEq] using actual_original_retained_near_indicator_sum w keep j
      have hL : (if keep j = true then (Criteria.near (w j) : ℝ) else 0) ≤ ((w j).l : ℝ) := by
        by_cases hj : keep j = true
        · rw [ite_eq_left hj]
          exact_mod_cast hPl.exceptional j
        · rw [ite_eq_right hj]
          exact Nat.cast_nonneg _
      exact hB.trans_le hL
  · intro b y hSupportY d hEff
    have hSq := hPl.intersection b y hSupportY d hEff
    have hBound : (Criteria.product (Criteria.vector n w) (Criteria.vector b y) : ℝ) ≤ R₀*(d : ℝ) := by
      apply (sq_le_sq₀ (Nat.cast_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
        (Nat.cast_nonneg d))).mp
      change (Criteria.product (Criteria.vector n w) (Criteria.vector b y) : ℝ)^2 ≤
        (Real.sqrt (Criteria.normSq (Criteria.vector n w) : ℝ)*(d : ℝ))^2
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
      exact_mod_cast hSq
    have hProd := actual_original_retained_product_real n b w y keep hPl.support
    change (Criteria.product (Criteria.vector n w) (Criteria.vector b y) : ℝ) =
      (∑ i, aV i * ((Sum.elim b (fun j => (y j).l) : I ⊕ J → ℕ) i : ℝ)) +
        ∑ r : Ret, aH r*(originalClusterNearWeight y (r.1.val,r.2) : ℝ) at hProd
    change (∑ i, aV i * ((Sum.elim b (fun j => (y j).l) : I ⊕ J → ℕ) i : ℝ)) +
      ∑ r : Ret, aH r * (originalClusterNearWeight y (r.1.val,r.2) : ℝ) ≤ R₀*(d : ℝ)
    linarith only [hBound,hProd]

end
end BiranII.OriginalClusterRetainedNefEquivalence
