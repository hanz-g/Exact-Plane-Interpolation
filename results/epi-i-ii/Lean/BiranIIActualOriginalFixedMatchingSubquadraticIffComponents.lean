import BiranIIActualOriginalFiniteMatchingEulerInputs
import BiranIIOriginalSubquadraticSeamComponentLimits
import BiranIIOriginalSubquadraticEulerForcesTwists
import BiranIIOriginalSubquadraticPlaneNormalized
import BiranIIOriginalPositiveBlockNormDirection

/-! The original Corollary 4.7 asymptotic argument for the literal
fixed matching map and literal triangular costs. The only outer
rank readback is its dimension as the same marked combined plane
kernel. This is provided by the actual geometric outer comparison;
the inputs are not an abstract Euler or rank hypothesis. -/
namespace BiranII.JointGluing
open Filter Topology Module LinearMap
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_original_fixed_matching_subquadratic_iff_components
    {K : Type u} [Field K]
    {A B : Type u} [Fintype A] [Fintype B]
    {J : B → Type u} [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
    {s : ℕ} (σ : A ⊕ B ≃ Fin s)
    (P : Fin s → K × K) (p : ∀ i,J i → K × K)
    (R : ℕ → ℝ) (d : ℕ → ℕ) (a : ℕ → A → ℕ) (n : ℕ → ∀ i,J i → ℕ)
    (k : ℕ → B → ℕ) (u₀ : A → ℝ) (u₁ : ∀ i,J i → ℝ)
    (hR : Tendsto R atTop atTop)
    (hd : Tendsto (fun j => (d j : ℝ)/R j) atTop (𝓝 1))
    (ha : ∀ i, Tendsto (fun j => (a j i : ℝ)/R j) atTop (𝓝 (u₀ i)))
    (hn : ∀ i t, Tendsto (fun j => (n j i t : ℝ)/R j) atTop (𝓝 (u₁ i t)))
    (hu₁ : ∀ i t, 0 < u₁ i t)
    (hUnit : (∑ i,u₀ i^2) + (∑ i,∑ t,u₁ i t^2) = 1)
    (V : ℕ → Type u) [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    [∀ j, FiniteDimensional K (V j)]
    (r : ∀ j i, V j →ₗ[K] Layer K (k j i))
    (g : ∀ j i, Layer K (k j i) ≃ₗ[K] Layer K (k j i))
    (hOut : ∀ j, finrank K (V j) =
      planeDim (fun t => Sum.elim (a j) (k j) (σ.symm t)) P (d j+1)) :
    let x (j : ℕ) (i : B) := Real.sqrt (∑ t,(n j i t : ℝ)^2)
    let M (j : ℕ) := fixedSeamDimension (k j) (n j) p (r j) (g j)
    let H₀ (j : ℕ) := planeDim (fun t => Sum.elim (a j) (k j) (σ.symm t)) P (d j+1)
    let H₁ (j : ℕ) (i : B) := planeDim (n j i) (p i) (k j i+1)
    Tendsto (fun j => (M j : ℝ)/(R j)^2) atTop (𝓝 0) ↔
      (∀ i, Tendsto (fun j => ((k j i : ℝ)-x j i)/R j) atTop (𝓝 0)) ∧
      Tendsto (fun j => (H₀ j : ℝ)/(R j)^2) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun j => (H₁ j i : ℝ)/(x j i)^2) atTop (𝓝 0) := by
  classical
  intro x M H₀ H₁
  let lam (i : B) := Real.sqrt (∑ t,u₁ i t^2)
  let χ₀ (j : ℕ) : ℤ := (tri (d j+1) : ℤ)-
    (jetLength (fun t => Sum.elim (a j) (k j) (σ.symm t)) : ℤ)
  let χ (j : ℕ) : ℤ := (tri (d j+1) : ℤ)-(jetLength (a j) : ℤ)-∑ i,(jetLength (n j i) : ℤ)
  have hFinite (j : ℕ) :=
    actual_original_finite_matching_euler_inputs σ P p (d j) (a j) (k j) (n j) (r j) (g j) (hOut j)
  have hβ (j : ℕ) (i : B) : tri (k j i) ≤ jetLength (n j i) + M j := (hFinite j).1 i
  have hSeam (j : ℕ) : H₀ j + ∑ i,H₁ j i ≤ M j + ∑ i,(k j i+1) := (hFinite j).2.1
  have hM (j : ℕ) : M j ≤ H₀ j + ∑ i,H₁ j i := (hFinite j).2.2.1
  have hχO (j : ℕ) : χ₀ j ≤ (H₀ j : ℤ) := (hFinite j).2.2.2.1
  have hχI (j : ℕ) (i : B) : (tri (k j i+1) : ℤ)-(jetLength (n j i) : ℤ) ≤ (H₁ j i : ℤ) :=
    (hFinite j).2.2.2.2.1 i
  have hEuler (j : ℕ) : χ₀ j + ∑ i,((tri (k j i+1) : ℤ)-(jetLength (n j i) : ℤ)) =
      χ j + ((∑ i,(k j i+1) : ℕ) : ℤ) := (hFinite j).2.2.2.2.2
  have hBlock (i : B) :=
    BiranII.original_positive_block_norm_direction R (fun j => n j i) (u₁ i) hR (hu₁ i) (hn i)
  have hLam (i : B) : 0 < lam i := (hBlock i).1
  have hRate (i : B) : Tendsto (fun j => x j i/R j) atTop (𝓝 (lam i)) := (hBlock i).2.1
  have hX (i : B) : Tendsto (fun j => x j i) atTop atTop := (hBlock i).2.2.1
  have hT (i : B) : Tendsto (fun j => (jetLength (n j i) : ℝ)/(R j)^2)
      atTop (𝓝 ((lam i)^2/2)) := by
    have h := BiranII.original_jetLength_normalized_limit R (fun j => n j i) (u₁ i) hR (hn i)
    have hSq : (lam i)^2 = ∑ t,u₁ i t^2 := Real.sq_sqrt (Finset.sum_nonneg fun t _ => sq_nonneg _)
    rwa [← hSq] at h
  have hA := BiranII.original_jetLength_normalized_limit R a u₀ hR ha
  have hInv : Tendsto (fun j => (R j)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hR
  have hD : Tendsto (fun j => ((d j+1 : ℕ) : ℝ)/R j) atTop (𝓝 1) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_div,one_div,add_zero] using hd.add hInv
  have hTri : Tendsto (fun j => (tri (d j+1) : ℝ)/(R j)^2) atTop (𝓝 ((1 : ℝ)/2)) := by
    have h := BiranII.original_jetLength_normalized_limit R (fun j (_ : Unit) => d j+1)
      (fun _ => (1 : ℝ)) hR (fun _ => hD)
    simpa [jetLength] using h
  have hSum : Tendsto (fun j => ∑ i,(jetLength (n j i) : ℝ)/(R j)^2)
      atTop (𝓝 (∑ i,(∑ t,u₁ i t^2)/2)) :=
    tendsto_finsetSum Finset.univ (fun i _ =>
      BiranII.original_jetLength_normalized_limit R (fun j => n j i) (u₁ i) hR (hn i))
  have hχ : Tendsto (fun j => (χ j : ℝ)/(R j)^2) atTop (𝓝 0) := by
    have h := (hTri.sub hA).sub hSum
    have hZ : (1 : ℝ)/2-(∑ i,u₀ i^2)/2-(∑ i,(∑ t,u₁ i t^2)/2)=0 := by
      rw [← Finset.sum_div]
      linarith only [hUnit]
    rw [hZ] at h
    simpa only [χ,Int.cast_sub,Int.cast_natCast,Int.cast_sum,sub_div,Finset.sum_div] using h
  constructor
  · intro hsmall
    obtain ⟨hK,hC,hO,hI⟩ :=
      BiranII.original_subquadratic_seam_component_limits R n k H₁ H₀ M
        (fun i => (lam i)^2/2) hR hsmall hT hβ hSeam
    have hKRate := BiranII.original_subquadratic_euler_forces_twist_norm
      R n k H₁ H₀ χ₀ χ lam hR (fun i => (hLam i).le) hT hK hC hO hI hχ hχO hχI hEuler
    have hNear (i : B) : Tendsto (fun j => ((k j i : ℝ)-x j i)/R j) atTop (𝓝 0) := by
      simpa only [sub_div,sub_self] using (hKRate i).sub (hRate i)
    refine ⟨hNear,hO,?_⟩
    intro i
    have h := (hI i).div ((hRate i).pow 2) (pow_ne_zero 2 (hLam i).ne')
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [hR.eventually (eventually_gt_atTop 0),
      (hX i).eventually (eventually_gt_atTop 0)] with j hj hx
    change ((H₁ j i : ℝ)/(R j)^2)/((x j i/R j)^2) = (H₁ j i : ℝ)/(x j i)^2
    field_simp [hj.ne',hx.ne']
  · rintro ⟨_hNear,hO,hInner⟩
    have hI (i : B) : Tendsto (fun j => (H₁ j i : ℝ)/(R j)^2) atTop (𝓝 0) := by
      have h := (hInner i).mul ((hRate i).pow 2)
      rw [zero_mul] at h
      refine h.congr' ?_
      filter_upwards [hR.eventually (eventually_gt_atTop 0),
        (hX i).eventually (eventually_gt_atTop 0)] with j hj hx
      field_simp [hj.ne',hx.ne']
    have hBoth : Tendsto (fun j => (H₀ j : ℝ)/(R j)^2+∑ i,(H₁ j i : ℝ)/(R j)^2)
        atTop (𝓝 0) := by
      have hs := tendsto_finsetSum Finset.univ (fun i _ => hI i)
      simpa only [Finset.sum_const_zero,add_zero] using hO.add hs
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBoth
    · exact Filter.Eventually.of_forall (fun j => div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    · exact Filter.Eventually.of_forall (fun j => by
        have h : (M j : ℝ) ≤ (H₀ j : ℝ)+∑ i,(H₁ j i : ℝ) := by exact_mod_cast hM j
        rw [← Finset.sum_div,← add_div]
        exact div_le_div_of_nonneg_right h (sq_nonneg _))

end
end BiranII.JointGluing
