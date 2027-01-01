import EPI.ExplicitOrders

/-! From the coordinate error to normalized Euclidean distance on the nonnegative unit sphere. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology
namespace Explicit

variable {D : Type*} [Fintype D] {r ρ : ℝ}

theorem box {z y : D → ℝ} (p : 0 < r)
    (e : ∀ i, |z i - y i| ≤ 3/r) :
    BiranII.radius (z-y) ≤ 3*Real.sqrt (Fintype.card D)/r := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [BiranII.radius_sq]
  calc
    _ ≤ ∑ _ : D, (3/r)^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [Pi.sub_apply,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (e i) _
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,div_pow,div_pow,mul_pow,
        Real.sq_sqrt (by positivity)]
      ring

theorem ray_unit (m : D → ℕ) (p : 0 < r) :
    unitOrder (ray r m) = unit m := by
  have e : BiranII.radius (ray r m) = Asymptotic.radius m / r := by
    change Real.sqrt (countSq _) = _
    rw [ray_square,Real.sqrt_div (by positivity),Real.sqrt_sq p.le]
    rfl
  funext i
  rw [unitOrder,e]
  exact div_div_div_cancel_right₀ p.ne' (m i) (Asymptotic.radius m)

theorem nearby (m : D → ℕ) (p : 0 < r) (b : 0 < ρ) (t : ρ ≤ 1)
    (a : 6*Real.sqrt (Fintype.card D)/ρ < r) (z : D → ℝ) (u : countSq z = 1)
    (e : ∀ i, |ray r m i - z i| ≤ 3/r) :
    unit m ∈ slice D ∧ BiranII.radius (z - unit m) < ρ := by
  have c := box (z:=z) (y:=ray r m) p (fun i => by rw [abs_sub_comm]; exact e i)
  have s : BiranII.radius z = 1 := (sphere_equiv _).mpr u
  have d : 2 * BiranII.radius (z - ray r m) < ρ := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left c (by norm_num)) ?_
    rw [← mul_div_assoc,div_lt_iff₀ p]
    rw [div_lt_iff₀ b] at a
    linarith
  have y : 0 < BiranII.radius (ray r m) := by
    have h := le_trans (le_abs_self _) (BiranII.radius_sub z (ray r m))
    linarith
  have v : 0 < BiranII.radius z := by rw [s];norm_num
  have g := BiranII.scaled_chord z (ray r m) v y
  have h : unitOrder z = z := by funext i; rw [unitOrder,s,div_one]
  rw [s,h,ray_unit _ p,one_mul] at g
  refine ⟨⟨(sphere_equiv _).mp ?_,fun i => div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)⟩,
    g.trans_lt d⟩
  rw [← ray_unit _ p]
  exact unit_order_norm _ y

end Explicit

end
end EPI.Quartet.Asymptotic
