import EPI.CapMargin

/-! Sum of the transformed coordinates and strict positivity of the canonical pairing for n ≥ 37. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology
open EPI.Quartet.Asymptotic
namespace Cap

variable {J I : Type*} [Fintype J] [Fintype I] {x : Input J I}


theorem total_order (x : Input J I) :
    2 * (∑ i, transform x i) = (∑ i, x i) + cost (transform x) := by
  have t (i : I) : 2 * (∑ j, transform x (.inr (i,j))) =
      (∑ j, x (.inr (i,j))) + 2 * spread (transform x) i := by
    simp [spread,transform,hadamard,Fin.sum_univ_succ]
    ring
  simp only [cost,Labels,Fintype.sum_sum_type,Fintype.sum_prod_type,mul_add,Finset.mul_sum,t,
    Finset.sum_add_distrib]
  have e (j : J) : transform x (.inl j) = x (.inl j) := rfl
  simp only [e,← Finset.mul_sum]
  ring

omit [Fintype I] [Fintype J] in
theorem spread_nonneg (x : Input J I) (i : I) : 0 ≤ spread (transform x) i := by
  simp [spread,transform,hadamard]
  positivity

theorem cost_nonneg (h : Inside x) : 0 ≤ cost (transform x) :=
  add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => spread_nonneg x i))
    (Finset.sum_nonneg fun j _ => (positive h (.inl j)).le)

theorem kappa_pos (h : Inside x) (n : 37 ≤ Fintype.card (Labels J I)) :
    0 < kappa (transform x) := by
  have g : (37:ℝ) ≤ Fintype.card (Labels J I) := by exact_mod_cast n
  have t : (6:ℝ) ≤ Real.sqrt ((Fintype.card (Labels J I):ℝ)-1) :=
    Real.le_sqrt_of_sq_le (by linarith)
  unfold kappa
  linarith [h.high,total_order x,cost_nonneg h]

end Cap

end
end EPI.Quartet.Asymptotic
