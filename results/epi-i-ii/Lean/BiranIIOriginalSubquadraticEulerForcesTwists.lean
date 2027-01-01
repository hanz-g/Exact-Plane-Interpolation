import BiranIIAdjacent
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Corollary 4.7, the original sum of Euler characteristics forces
the actual twist at each inner component to have the original norm
as its limiting slope. Only the literal Euler polynomials, signed
upper bounds by each actual h0, and the prior seam estimates enter. -/
namespace BiranII
open Filter Topology
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u v

theorem original_subquadratic_euler_forces_twist_norm
    {I : Type u} [Fintype I] {J : I → Type v} [∀ i, Fintype (J i)]
    (R : ℕ → ℝ) (n : ℕ → ∀ i, J i → ℕ) (k hInner : ℕ → I → ℕ)
    (hOuter : ℕ → ℕ) (χOuter χ : ℕ → ℤ) (x : I → ℝ)
    (hR : Tendsto R atTop atTop) (hx : ∀ i, 0 ≤ x i)
    (hCost : ∀ i, Tendsto (fun j => (jetLength (n j i) : ℝ)/(R j)^2) atTop (𝓝 ((x i)^2/2)))
    (hK : ∀ i, Tendsto (fun j => (k j i : ℝ)/(R j)^2) atTop (𝓝 0))
    (hC : Tendsto (fun j => ((∑ i, (k j i + 1) : ℕ) : ℝ)/(R j)^2) atTop (𝓝 0))
    (hO : Tendsto (fun j => (hOuter j : ℝ)/(R j)^2) atTop (𝓝 0))
    (hI : ∀ i, Tendsto (fun j => (hInner j i : ℝ)/(R j)^2) atTop (𝓝 0))
    (hχ : Tendsto (fun j => (χ j : ℝ)/(R j)^2) atTop (𝓝 0))
    (hχO : ∀ j, χOuter j ≤ (hOuter j : ℤ))
    (hχI : ∀ j i, (tri (k j i+1) : ℤ)-(jetLength (n j i) : ℤ) ≤ (hInner j i : ℤ))
    (hEuler : ∀ j, χOuter j + ∑ i,((tri (k j i+1) : ℤ)-(jetLength (n j i) : ℤ)) =
      χ j + ((∑ i, (k j i + 1) : ℕ) : ℤ)) :
    ∀ i, Tendsto (fun j => (k j i : ℝ)/R j) atTop (𝓝 (x i)) := by
  classical
  let N (j : ℕ) (i : I) : ℝ :=
    ((tri (k j i+1) : ℝ)-(jetLength (n j i) : ℝ))/(R j)^2
  let O (j : ℕ) : ℝ := (χOuter j : ℝ)/(R j)^2
  let S (j : ℕ) : ℝ := O j+∑ i,N j i
  let U (j : ℕ) (i : I) : ℝ := (hInner j i : ℝ)/(R j)^2
  let V (j : ℕ) : ℝ := (hOuter j : ℝ)/(R j)^2
  have hS : Tendsto S atTop (𝓝 0) := by
    have h := hχ.add hC
    rw [add_zero] at h
    refine h.congr' (Filter.Eventually.of_forall ?_)
    intro j
    have he : (χOuter j : ℝ) + ∑ i,((tri (k j i+1) : ℝ)-(jetLength (n j i) : ℝ)) =
        (χ j : ℝ) + ((∑ i, (k j i + 1) : ℕ) : ℝ) := by exact_mod_cast hEuler j
    change (χ j : ℝ)/(R j)^2+((∑ i, (k j i + 1) : ℕ) : ℝ)/(R j)^2 =
      (χOuter j : ℝ)/(R j)^2+
        ∑ i,((tri (k j i+1) : ℝ)-(jetLength (n j i) : ℝ))/(R j)^2
    rw [← Finset.sum_div,← add_div,← add_div,he]
  have hOle (j : ℕ) : O j ≤ V j :=
    div_le_div_of_nonneg_right (by exact_mod_cast hχO j) (sq_nonneg _)
  have hIle (j : ℕ) (i : I) : N j i ≤ U j i :=
    div_le_div_of_nonneg_right (by exact_mod_cast hχI j i) (sq_nonneg _)
  intro i
  have hOther : Tendsto (fun j => ∑ l ∈ Finset.univ.erase i,U j l) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.univ.erase i) (fun l _ => hI l)
  have hLo : Tendsto (fun j => S j-V j-∑ l ∈ Finset.univ.erase i,U j l) atTop (𝓝 0) := by
    simpa only [sub_zero] using (hS.sub hO).sub hOther
  have hN : Tendsto (fun j => N j i) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo (hI i)
    · apply Filter.Eventually.of_forall
      intro j
      have hOtherLe : (∑ l ∈ Finset.univ.erase i,N j l) ≤
          ∑ l ∈ Finset.univ.erase i,U j l :=
        Finset.sum_le_sum (fun l _ => hIle j l)
      have hSum : (∑ l ∈ Finset.univ.erase i,N j l)+N j i = ∑ l,N j l :=
        Finset.sum_erase_add Finset.univ (N j) (Finset.mem_univ i)
      have hSplit : S j = O j+((∑ l ∈ Finset.univ.erase i,N j l)+N j i) := by
        rw [hSum]
      linarith only [hOle j,hOtherLe,hSplit]
    · exact Filter.Eventually.of_forall (fun j => hIle j i)
  have hTri : Tendsto (fun j => (tri (k j i+1) : ℝ)/(R j)^2)
      atTop (𝓝 ((x i)^2/2)) := by
    have h := hN.add (hCost i)
    rw [zero_add] at h
    refine h.congr' (Filter.Eventually.of_forall ?_)
    intro j
    dsimp [N]
    ring
  have hInv : Tendsto (fun j => (R j)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hR
  have hConst : Tendsto (fun j => (2 : ℝ)/(R j)^2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,inv_pow] using (hInv.pow 2).const_mul 2
  have hLin : Tendsto (fun j => (3*(k j i : ℝ)+2)/(R j)^2) atTop (𝓝 0) := by
    simpa [add_div,mul_div_assoc] using ((hK i).const_mul 3).add hConst
  have hSq : Tendsto (fun j => ((k j i : ℝ)/R j)^2) atTop (𝓝 ((x i)^2)) := by
    have h := (hTri.const_mul 2).sub hLin
    have ha : 2*((x i)^2/2)-0=(x i)^2 := by ring
    rw [ha] at h
    refine h.congr' (Filter.Eventually.of_forall ?_)
    intro j
    have ht : 2*(tri (k j i+1) : ℝ) = (k j i : ℝ)^2+3*(k j i : ℝ)+2 := by
      have hh : 2*(tri (k j i+1) : ℝ) =
          ((k j i : ℝ)+1)*((k j i : ℝ)+1+1) := by exact_mod_cast tri_double (k j i+1)
      nlinarith only [hh]
    change 2*((tri (k j i+1) : ℝ)/(R j)^2) -
      (3*(k j i : ℝ)+2)/(R j)^2 = ((k j i : ℝ)/R j)^2
    rw [← mul_div_assoc,← sub_div,div_pow,ht]
    ring
  have hRoot := (Real.continuous_sqrt.tendsto ((x i)^2)).comp hSq
  change Tendsto (fun j => Real.sqrt (((k j i : ℝ)/R j)^2))
    atTop (𝓝 (Real.sqrt ((x i)^2))) at hRoot
  rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (hx i)] at hRoot
  refine hRoot.congr' ?_
  filter_upwards [hR.eventually (eventually_gt_atTop 0)] with j hj
  rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hj.le)]

end
end BiranII
