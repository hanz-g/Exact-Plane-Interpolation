import BiranIIRadius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Euclidean chordal distance represented without a choice of
    enumeration or a normed-space structure on the coordinates. -/
namespace BiranII
noncomputable section
variable {ι : Type*} [Fintype ι] (x y : ι → ℝ)

def unitOrder : ι → ℝ := fun i => x i / radius x

theorem radius_add_sq : radius (x+y)^2 =
    radius x ^ 2 + 2*(∑ i, x i * y i) + radius y ^ 2 := by
  rw [radius_sq,radius_sq,radius_sq,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply]
  ring

theorem radius_pair : (∑ i, x i * y i) ≤ radius x * radius y := by
  rw [radius,radius,← Real.sqrt_mul (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq _ x y)

theorem radius_triangle : radius (x+y) ≤ radius x + radius y := by
  have g : radius (x+y)^2 ≤ (radius x+radius y)^2 := by
    rw [radius_add_sq]
    linarith [radius_pair x y]
  exact le_of_sq_le_sq g (add_nonneg (radius_nonneg x) (radius_nonneg y))

theorem radius_smul (a : ℝ) : radius (a • x) = |a| * radius x := by
  have h : (radius (a • x))^2 = (|a| * radius x)^2 := by
    rw [radius_sq,mul_pow,sq_abs,radius_sq,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_pow a (x i) 2
  exact (sq_eq_sq₀ (radius_nonneg _) (mul_nonneg (abs_nonneg _) (radius_nonneg _))).mp h

theorem radius_sub : |radius x - radius y| ≤ radius (x-y) := by
  have a := radius_triangle (x-y) y
  have b := radius_triangle (y-x) x
  rw [sub_add_cancel] at a
  rw [sub_add_cancel,show y-x=(-1:ℝ) • (x-y) by rw [neg_one_smul,neg_sub],
    radius_smul,abs_neg,abs_one,one_mul] at b
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem unit_order_norm (hx : 0 < radius x) : radius (unitOrder x) = 1 := by
  have h : unitOrder x = (radius x)⁻¹ • x := by
    funext i
    rw [unitOrder,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  rw [h,radius_smul,abs_of_pos (inv_pos.mpr hx),inv_mul_cancel₀ hx.ne']

theorem scale_unit_order (hx : 0 < radius x) : radius x • unitOrder x = x := by
  funext i
  rw [Pi.smul_apply,unitOrder,smul_eq_mul,mul_div_cancel₀ _ hx.ne']

theorem scaled_chord (hx : 0 < radius x) (hy : 0 < radius y) :
    radius x * radius (unitOrder x-unitOrder y) ≤ 2 * radius (x-y) := by
  have e : radius x • (unitOrder x-unitOrder y) =
      (x-y)+(radius y-radius x) • unitOrder y := by
    rw [smul_sub,scale_unit_order x hx,sub_smul,scale_unit_order y hy]
    rw [← add_sub_assoc,sub_add_cancel]
  have g := radius_triangle (x-y) ((radius y-radius x) • unitOrder y)
  rw [← e,radius_smul,abs_of_pos hx,radius_smul,unit_order_norm y hy,mul_one,
    abs_sub_comm (radius y)] at g
  linarith [radius_sub x y]
end
end BiranII
