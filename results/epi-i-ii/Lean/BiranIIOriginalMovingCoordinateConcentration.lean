import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact finite concentration behind original II Lemma 11.3, now in
a form uniform in all unit directions and all moving degree choices.
When the actual native moving coordinates are substituted, Q=M²,
s can be the actual P(D), and K=(∑m)-3d is minus native λ(M).
No geometric or limiting assertion is assumed here. -/
namespace BiranII.OriginalMovingCoordinateConcentration
open scoped BigOperators
open Finset
set_option autoImplicit false
noncomputable section
universe u
variable {α : Type u} [Fintype α]

theorem original_moving_coordinate_concentration
    (x m : α → ℝ) (d s : ℝ)
    (hd : 0 ≤ d)
    (hx : (∑ i, x i ^ 2) = 1)
    (hSq : 0 ≤ d^2 - ∑ i, m i ^ 2)
    (hS : d - (∑ i, x i * m i) ≤ s) :
    d^2 - (∑ i, m i ^ 2) ≤ 2*d*s ∧
    (∑ i, (m i-d*x i)^2) ≤ 2*d*s ∧
    ((∑ i, m i)-3*d-((∑ i, x i)-3)*d)^2 ≤
      2*(Fintype.card α : ℝ)*d*s := by
  classical
  let Q := d^2 - ∑ i, m i ^ 2
  let sM := d - ∑ i, x i*m i
  let e (i : α) := m i-d*x i
  have hId : (∑ i, e i^2) = 2*d*sM-Q := by
    calc
      _ = ∑ i, ((m i)^2 + d^2*(x i)^2 - 2*d*(x i*m i)) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [e]
        ring
      _ = (∑ i, (m i)^2) + d^2*(∑ i, (x i)^2) -
          2*d*(∑ i, x i*m i) := by
        simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
      _ = _ := by rw [hx]; dsimp only [sM,Q]; ring
  have hS₁ : 2*d*sM ≤ 2*d*s :=
    mul_le_mul_of_nonneg_left hS (by positivity)
  have hQ : 0 ≤ Q := hSq
  have hE : 0 ≤ ∑ i, e i^2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (e i))
  have hQ' : Q ≤ 2*d*s := by linarith only [hId,hS₁,hE]
  have hE' : (∑ i, e i^2) ≤ 2*d*s := by linarith only [hId,hS₁,hQ]
  have hK : (∑ i, e i) = (∑ i, m i)-3*d-((∑ i, x i)-3)*d := by
    simp only [e,Finset.sum_sub_distrib,←Finset.mul_sum]
    ring
  have hCS : (∑ i, e i)^2 ≤ (Fintype.card α : ℝ)*∑ i, e i^2 := by
    simpa using (Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset α) (fun _ : α => (1 : ℝ)) e)
  have hK' := hCS.trans (mul_le_mul_of_nonneg_left hE' (by positivity : (0 : ℝ) ≤ Fintype.card α))
  rw [hK] at hK'
  refine ⟨hQ',hE',?_⟩
  calc
    _ ≤ (Fintype.card α : ℝ)*(2*d*s) := hK'
    _ = _ := by ring
end
end BiranII.OriginalMovingCoordinateConcentration
