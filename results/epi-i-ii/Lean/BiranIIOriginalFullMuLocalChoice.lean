import EPI.AsymptoticLimits

/-! Paper II, Theorem 11.1, exact local choice on the original nonnegative unit sphere before
compact selection. The literal quartet transform preserves the marked slice. Every permitted
positive near or singleton coefficient v with μ=min(v,κ) either uses the degree μ=min(1,κ)
branch or retains that same raw positive coefficient in the near or singleton movement branch.
No native rank conclusion. -/
namespace BiranII.OriginalFullMuLocalChoice
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Criteria EPI.Quartet.Asymptotic
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u v
variable {I : Type u} [Fintype I] {J : Type v} [Fintype J]

theorem actual_original_transformed_unit_slice
    (y : Input I J) (hy : y ∈ slice (Labels I J)) :
    transform y ∈ slice (Labels I J) := by
  classical
  obtain ⟨hy₁,hy₂⟩ := hy
  refine ⟨(isometry y).trans hy₁,?_⟩
  rintro (i|⟨j,b⟩)
  · exact hy₂ (.inl i)
  · change 0 ≤ hadamard (fun i => y (.inr (j,i))) b
    fin_cases b
    · change 0 ≤ (y (.inr (j,0))+y (.inr (j,1))+y (.inr (j,2))+y (.inr (j,3)))/2
      exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (hy₂ _) (hy₂ _)) (hy₂ _)) (hy₂ _)) (by norm_num)
    · change 0 ≤ |y (.inr (j,0))+y (.inr (j,1))-y (.inr (j,2))-y (.inr (j,3))|/2
      exact div_nonneg (abs_nonneg _) (by norm_num)
    · change 0 ≤ |y (.inr (j,0))+y (.inr (j,2))-y (.inr (j,1))-y (.inr (j,3))|/2
      exact div_nonneg (abs_nonneg _) (by norm_num)
    · change 0 ≤ |y (.inr (j,0))+y (.inr (j,3))-y (.inr (j,1))-y (.inr (j,2))|/2
      exact div_nonneg (abs_nonneg _) (by norm_num)

theorem actual_original_full_mu_local_choice
    (y : Input I J) (hy : y ∈ slice (Labels I J))
    (hLocal :
      (kappa (transform y)+2*min 1 (kappa (transform y)) < (∑ j, excess (transform y) j) ∨
          ∃ j, kappa (transform y)+min 1 (kappa (transform y)) < excess (transform y) j) ∨
      ((∃ b : J × Fin 3, 0 < transform y (.inr (b.1,b.2.succ)) ∧
        (kappa (transform y)+2*min (transform y (.inr (b.1,b.2.succ))) (kappa (transform y)) < (∑ j, excess (transform y) j) ∨
          ∃ j, kappa (transform y)+min (transform y (.inr (b.1,b.2.succ))) (kappa (transform y)) < excess (transform y) j)) ∨
       ∃ i : I, 0 < transform y (.inl i) ∧
        (kappa (transform y)+2*min (transform y (.inl i)) (kappa (transform y)) < (∑ j, excess (transform y) j) ∨
          ∃ j, kappa (transform y)+min (transform y (.inl i)) (kappa (transform y)) < excess (transform y) j))) :

      (kappa (transform y)+2*min 1 (kappa (transform y)) < (∑ j, excess (transform y) j) ∨
          ∃ j, kappa (transform y)+min 1 (kappa (transform y)) < excess (transform y) j) ∨
      ((∃ b : J × Fin 3, 0 < transform y (.inr (b.1,b.2.succ)) ∧
        (kappa (transform y)+2*transform y (.inr (b.1,b.2.succ)) < (∑ j, excess (transform y) j) ∨
          ∃ j, kappa (transform y)+transform y (.inr (b.1,b.2.succ)) < excess (transform y) j)) ∨
       ∃ i : I, 0 < transform y (.inl i) ∧
        (kappa (transform y)+2*transform y (.inl i) < (∑ j, excess (transform y) j) ∨
          ∃ j, kappa (transform y)+transform y (.inl i) < excess (transform y) j)) := by
  classical
  let c : Input I J := transform y
  let Test (v : ℝ) : Prop :=
    kappa c+2*v < (∑ j, excess c j) ∨ ∃ j, kappa c+v < excess c j
  have hCoeff (i : Labels I J) : c i ≤ 1 := by
    have hEq : countSq c = 1 := (actual_original_transformed_unit_slice y hy).1
    have hLe : c i ^ 2 ≤ countSq c := by
      unfold countSq
      exact Finset.single_le_sum (fun j _ => sq_nonneg (c j)) (Finset.mem_univ i)
    rw [hEq] at hLe
    by_contra! h
    have hPosProd : 0 < (c i-1)*(c i+1) := by
      exact mul_pos (sub_pos.mpr h) (by linarith only [h])
    nlinarith only [hPosProd,hLe]
  have hSwitch (v : ℝ) (hv : v ≤ 1) (h : Test (min v (kappa c))) :
      Test (min 1 (kappa c)) ∨ Test v := by
    by_cases hk : kappa c ≤ v
    · left
      rw [min_eq_right hk] at h
      rw [min_eq_right (hk.trans hv)]
      exact h
    · right
      rw [min_eq_left (le_of_not_ge hk)] at h
      exact h
  rcases hLocal with hd|⟨b,hv,hm⟩|⟨i,hv,hm⟩
  · exact Or.inl hd
  · rcases hSwitch (c (.inr (b.1,b.2.succ))) (hCoeff _) hm with hD|hB
    · exact Or.inl hD
    · exact Or.inr (Or.inl ⟨b,hv,hB⟩)
  · rcases hSwitch (c (.inl i)) (hCoeff _) hm with hD|hI
    · exact Or.inl hD
    · exact Or.inr (Or.inr ⟨i,hv,hI⟩)

end
end BiranII.OriginalFullMuLocalChoice
