import BiranIIActualProjectedMinimumFiniteSeamDifference
import BiranIINativeTopJetTraceDefects
import BiranIIAdjacent
import BiranIIInterpolation

/-! The finite literal inputs to the asymptotic proof of Corollary
4.7. Each inner beta is the genuine lower kernel of the same marked
top-layer map, and the two Euler characteristics are the printed
triangular costs at the exact same weights. The single outer rank
readback is supplied by the actual outer surface, not a new rank
hypothesis in the geometric theorem. -/
namespace BiranII.JointGluing
open Module LinearMap
open BiranII.NativeTopJetTraceDefects BiranII.NativeMatrixMovedMatchingMinimum
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_original_finite_matching_euler_inputs
    {K : Type u} [Field K]
    {A B : Type u} [Fintype A] [Fintype B] {J : B → Type u} [∀ i, Fintype (J i)]
    {s : ℕ} (σ : A ⊕ B ≃ Fin s)
    (P : Fin s → K × K) (p : ∀ i, J i → K × K)
    (d : ℕ) (a : A → ℕ) (k : B → ℕ) (n : ∀ i, J i → ℕ)
    {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (r : ∀ i, V →ₗ[K] Layer K (k i))
    (g : ∀ i, Layer K (k i) ≃ₗ[K] Layer K (k i))
    (hOut : finrank K V = planeDim (fun t => Sum.elim a k (σ.symm t)) P (d+1)) :
    let mF (t : Fin s) := Sum.elim a k (σ.symm t)
    let M := fixedSeamDimension k n p r g
    let H₀ := planeDim mF P (d+1)
    let H₁ (i : B) := planeDim (n i) (p i) (k i+1)
    let χ₀ : ℤ := (tri (d+1) : ℤ)-(jetLength mF : ℤ)
    let χ : ℤ := (tri (d+1) : ℤ)-(jetLength a : ℤ)-∑ i,(jetLength (n i) : ℤ)
    (∀ i, tri (k i) ≤ jetLength (n i) + M) ∧
    H₀ + ∑ i,H₁ i ≤ M + ∑ i,(k i+1) ∧
    M ≤ H₀ + ∑ i,H₁ i ∧
    χ₀ ≤ (H₀ : ℤ) ∧
    (∀ i, (tri (k i+1) : ℤ)-(jetLength (n i) : ℤ) ≤ (H₁ i : ℤ)) ∧
    χ₀ + ∑ i,((tri (k i+1) : ℤ)-(jetLength (n i) : ℤ)) =
      χ + ((∑ i,(k i+1) : ℕ) : ℤ) := by
  classical
  intro mF M H₀ H₁ χ₀ χ
  have hT := actual_fixed_marked_seam_total_bound k n p r g
  change 0 ≤ ((finrank K V + ∑ i,H₁ i : ℕ) : ℤ)-(M : ℤ) ∧
    ((finrank K V + ∑ i,H₁ i : ℕ) : ℤ)-(M : ℤ) ≤ ((∑ i,(k i+1) : ℕ) : ℤ) at hT
  have hOut' : finrank K V = H₀ := hOut
  rw [hOut'] at hT
  have hSeam : H₀ + ∑ i,H₁ i ≤ M + ∑ i,(k i+1) := by omega
  have hM : M ≤ H₀ + ∑ i,H₁ i := by omega
  have hβ (i : B) : tri (k i) ≤ jetLength (n i) + M := by
    have hβEq : fixedTraceBeta k n p i = planeDim (n i) (p i) (k i) :=
      actual_topJetTrace_beta_dimension (n i) (p i) (k i)
    have hS := fixed_seam_dimension_eq k n p r g
    change M = _ at hS
    have hLe : fixedTraceBeta k n p i ≤ ∑ j,fixedTraceBeta k n p j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (fixedTraceBeta k n p j)) (Finset.mem_univ i)
    have hLower := space_lower (n i) (p i) (k i)
    omega
  have hχ₀ : χ₀ ≤ (H₀ : ℤ) := by
    have h : tri (d+1)-jetLength mF ≤ H₀ := space_lower mF P (d+1)
    have h' : tri (d+1) ≤ jetLength mF+H₀ := by omega
    have hz : (tri (d+1) : ℤ) ≤ (jetLength mF : ℤ)+(H₀ : ℤ) := by exact_mod_cast h'
    change (tri (d+1) : ℤ)-(jetLength mF : ℤ) ≤ (H₀ : ℤ)
    omega
  have hχ₁ (i : B) : (tri (k i+1) : ℤ)-(jetLength (n i) : ℤ) ≤ (H₁ i : ℤ) := by
    have h : tri (k i+1)-jetLength (n i) ≤ H₁ i := space_lower (n i) (p i) (k i+1)
    have h' : tri (k i+1) ≤ jetLength (n i)+H₁ i := by omega
    have hz : (tri (k i+1) : ℤ) ≤ (jetLength (n i) : ℤ)+(H₁ i : ℤ) := by exact_mod_cast h'
    omega
  have hF : jetLength mF = jetLength a + ∑ i,tri (k i) := by
    unfold jetLength
    rw [← σ.sum_comp (fun t => tri (mF t)),Fintype.sum_sum_type]
    simp only [mF,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
  have hS : (∑ i,(tri (k i+1) : ℤ)) =
      (∑ i,(tri (k i) : ℤ)) + ((∑ i,(k i+1) : ℕ) : ℤ) := by
    rw [Nat.cast_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h := tri_step (k i)
    exact_mod_cast (show tri (k i+1)=tri (k i)+(k i+1) by omega)
  refine ⟨hβ,hSeam,hM,hχ₀,hχ₁,?_⟩
  change (tri (d+1) : ℤ)-(jetLength mF : ℤ) +
      (∑ i,((tri (k i+1) : ℤ)-(jetLength (n i) : ℤ))) =
    (tri (d+1) : ℤ)-(jetLength a : ℤ)-(∑ i,(jetLength (n i) : ℤ)) +
      ((∑ i,(k i+1) : ℕ) : ℤ)
  rw [hF,Nat.cast_add,Nat.cast_sum,Finset.sum_sub_distrib,hS]
  ring

end
end BiranII.JointGluing
