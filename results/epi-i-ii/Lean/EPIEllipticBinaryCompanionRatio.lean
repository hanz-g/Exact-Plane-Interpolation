import EPIEllipticBinaryCompanionForm

/-! The polynomial shear and the fractional linear change agree on the full completed local frame. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}

variable {S : Type*} [Field S]
local notation "B₁" => PowerSeries (PowerSeries S)
variable {a u v : PowerSeries S} {x y : Rows S n}
variable {M G : PowerSeries (PowerSeries S)} (δ : PowerSeries S) {d : ℕ}


theorem eval_reframe (x : Rows S n) (M G : B₁) :
    evaluateFrame M G n (fromTop (reframe δ n x)) = M * put G (shifted δ x) := by
  rw [evaluateFrame]
  apply congrArg (M * ·)
  change _ = Polynomial.eval₂ C G (shifted δ x)
  rw [Polynomial.eval₂_eq_sum_range' C (Nat.lt_succ_of_le (shifted_degree δ x)) G]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [fromTop_reframe _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),mul_comm]

theorem reframe_pull (x : Rows S n) (p : LocalChange M G) :
    pullFrame n M G (reframe δ n x) =
      pullFrame n (M * companionScale δ G ^ n) (newRatio δ p) x := by
  funext i
  rw [pullFrame_coeff,pullFrame_coeff,eval_reframe,evaluateFrame,mul_assoc]
  apply congrArg (coeff i)
  apply congrArg (M * ·)
  simp only [shifted,map_sum,map_mul,map_pow,put_X,map_add,put_C,map_one,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have b := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  let E := companionScale δ G
  change G^j * E^(n-j) * _ = E^n * (newRatio δ p^j * _)
  rw [← mul_assoc,show E^n = E^j*E^(n-j) by rw [← pow_add,Nat.add_sub_of_le b],
    mul_comm (E^j*_),← mul_assoc,← mul_pow,show newRatio δ p * E = G from restore_ratio δ p]

end
end EPI.Elliptic.Binary
