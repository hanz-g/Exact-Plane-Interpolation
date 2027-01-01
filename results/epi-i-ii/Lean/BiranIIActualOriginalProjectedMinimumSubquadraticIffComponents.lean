import BiranIIActualOriginalFixedMatchingSubquadraticIffComponents

/-! The last, minimizing-tuple assertion of original Paper II
Corollary 4.7. Take the exact actual winner supplied by the geometric
projectedMinimum of Theorem 3.1 on each selected marked roster. No
abstract minimum, choice of different marks, or assumed realization
of a minimizing tuple enters the statement. -/
namespace BiranII.JointGluing
open Filter Topology Module LinearMap
open BiranII.NativeRetainedProjectiveTwistAction
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_original_projected_minimum_subquadratic_iff_components
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {A B : Type u} [Fintype A] [Fintype B] [DecidableEq B]
    {J : B → Type u} (F : ∀ i, Finset (J i)) [∀ i, Nonempty (F i)]
    {s : ℕ} (σ : A ⊕ B ≃ Fin s)
    (P : Fin s → K × K) (p : ∀ i,J i → K × K)
    (R : ℕ → ℝ) (d : ℕ → ℕ) (a : ℕ → A → ℕ) (n : ℕ → ∀ i,J i → ℕ)
    (k : ℕ → B → ℕ) (u₀ : A → ℝ) (u₁ : ∀ i,F i → ℝ)
    (hR : Tendsto R atTop atTop)
    (hd : Tendsto (fun j => (d j : ℝ)/R j) atTop (𝓝 1))
    (ha : ∀ i, Tendsto (fun j => (a j i : ℝ)/R j) atTop (𝓝 (u₀ i)))
    (hn : ∀ i (t : F i), Tendsto (fun j => (n j i t.val : ℝ)/R j) atTop (𝓝 (u₁ i t)))
    (hu₁ : ∀ i t, 0 < u₁ i t)
    (hUnit : (∑ i,u₀ i^2) + (∑ i,∑ t,u₁ i t^2) = 1)
    (V : ℕ → Type u) [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    [∀ j, FiniteDimensional K (V j)]
    (r : ∀ j i, V j →ₗ[K] Layer K (k j i)) (bnd : ℕ → ℤ)
    (hMin : ∀ j, projectedMinimum F (n j) p (k j) (r j) (bnd j))
    (hOut : ∀ j, finrank K (V j) =
      planeDim (fun t => Sum.elim (a j) (k j) (σ.symm t)) P (d j+1)) :
    let x (j : ℕ) (i : B) := Real.sqrt (∑ t : F i,(n j i t.val : ℝ)^2)
    let H₀ (j : ℕ) := planeDim (fun t => Sum.elim (a j) (k j) (σ.symm t)) P (d j+1)
    let H₁ (j : ℕ) (i : B) := planeDim (fun t : F i => n j i t.val)
      (fun t : F i => p i t.val) (k j i+1)
    Tendsto (fun j => (bnd j : ℝ)/(R j)^2) atTop (𝓝 0) ↔
      (∀ i, Tendsto (fun j => ((k j i : ℝ)-x j i)/R j) atTop (𝓝 0)) ∧
      Tendsto (fun j => (H₀ j : ℝ)/(R j)^2) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun j => (H₁ j i : ℝ)/(x j i)^2) atTop (𝓝 0) := by
  classical
  intro _x _H₀ _H₁
  let NN (j : ℕ) (i : B) (t : F i) := n j i t.val
  let PP (i : B) (t : F i) := p i t.val
  have hWitness (j : ℕ) :
      ∃ g : ∀ i, Layer K (k j i) ≃ₗ[K] Layer K (k j i),
        (fixedSeamDimension (k j) (NN j) PP (r j) g : ℤ) = bnd j := by
    let _ : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
    have h := hMin j
    unfold projectedMinimum at h
    obtain ⟨x₀,Δ,hx₀,_hDense,_hAll,_hLower,hGood⟩ := h
    have hAt := hGood x₀ hx₀
    obtain ⟨g,_hg,_hGround,_hTwist,hgEq⟩ := hAt.2.2
    let a₀ : ∀ i, Layer K (k j i) ≃ₗ[K] Layer K (k j i) :=
      fun i => actualRetainedProjectiveBinaryAction K (g i) (k j i)
    exact ⟨a₀,(congrArg (fun z : ℕ => (z : ℤ)) hgEq).trans hAt.2.1⟩
  choose g hg using hWitness
  have hIff :=
    actual_original_fixed_matching_subquadratic_iff_components
      (J := fun i => ↥(F i)) σ P PP R d a NN k u₀ u₁
      hR hd ha hn hu₁ hUnit V r g hOut
  have hEq : (fun j => (bnd j : ℝ)/(R j)^2) =
      (fun j => (fixedSeamDimension (k j) (NN j) PP (r j) (g j) : ℝ)/(R j)^2) := by
    funext j
    have h : (bnd j : ℝ) =
        (fixedSeamDimension (k j) (NN j) PP (r j) (g j) : ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) (hg j).symm
    rw [h]
  rw [hEq]
  exact hIff

end
end BiranII.JointGluing
