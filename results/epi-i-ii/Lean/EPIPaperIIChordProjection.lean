import BiranIITransport

/-! Sharp outward projection and a uniform inward error at the integral seam. -/

namespace BiranII.Chord
noncomputable section
set_option autoImplicit false
open Finset
variable {α ι : Type*} [Fintype α] [Fintype ι]
variable {K : Type*} [Field K] [CharZero K]

section
/-! Exact loss of squared distance under radial projection. No triangle estimate. -/
theorem diff_sq (x y : ι → ℝ) :
    radius (x-y)^2 = radius x^2 + radius y^2 - 2 * ∑ i, x i * y i := by
  rw [radius_sq,radius_sq,radius_sq,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply]
  ring

theorem unit_diff {x y : ι → ℝ} (hx : radius x = 1) (hy : radius y = 1) :
    radius (x-y)^2 = 2 - 2 * ∑ i, x i * y i := by
  rw [diff_sq,hx,hy]
  ring

theorem polar {x y : ι → ℝ} (hx : radius x = 1) (hy : radius y = 1)
    (a b : ℝ) :
    radius (a • x - b • y)^2 = (a-b)^2 + a*b*radius (x-y)^2 := by
  rw [diff_sq,radius_smul,radius_smul,hx,hy,mul_one,mul_one,sq_abs,sq_abs,unit_diff hx hy]
  have he : (∑ i, (a • x) i * (b • y) i) = a*b*∑ i, x i * y i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  rw [he]
  ring

theorem radial {x y : ι → ℝ} (hx : 0 < radius x) (hy : 0 < radius y) :
    radius (x-y)^2 =
      (radius x-radius y)^2 + radius x*radius y*radius (unitOrder x-unitOrder y)^2 := by
  have e := polar (unit_order_norm x hx) (unit_order_norm y hy) (radius x) (radius y)
  rwa [scale_unit_order x hx,scale_unit_order y hy] at e

theorem outward {x y : ι → ℝ} (hx : 0 < radius x) (he : radius x ≤ radius y) :
    radius x * radius (unitOrder x-unitOrder y) ≤ radius (x-y) := by
  apply le_of_sq_le_sq _ (radius_nonneg _)
  rw [radial hx (hx.trans_le he),mul_pow,sq (radius x)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hx.le)
    (sq_nonneg _)).trans (le_add_of_nonneg_left (sq_nonneg _))
end

section
/-! The inward step is shorter than one. Its normalized error has a universal bound. -/
theorem inward_scalar {R T z : ℝ} (hR : 0 ≤ R) (hT : 1 ≤ T)
    (he : (R-T)^2 + R*T*z^2 ≤ 1) :
    (R*z)^2 ≤ 32/27 := by
  by_cases h : R ≤ T
  · calc
      _ = R*R*z^2 := by ring
      _ ≤ R*T*z^2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hR) (sq_nonneg z)
      _ ≤ 32/27 := by linarith [sq_nonneg (R-T)]
  replace h := lt_of_not_ge h
  let e := R-T
  have hp : 0 ≤ e := sub_nonneg.mpr h.le
  have hv : R ≤ (1+e)*T := by dsimp [e]; nlinarith [mul_nonneg hp (sub_nonneg.mpr hT)]
  calc
    (R*z)^2 = (R*z^2)*R := by ring
    _ ≤ (R*z^2)*((1+e)*T) := mul_le_mul_of_nonneg_left hv (by positivity)
    _ = (1+e)*(R*T*z^2) := by ring
    _ ≤ (1+e)*(1-e^2) := mul_le_mul_of_nonneg_left (by dsimp [e]; linarith) (by positivity)
    _ ≤ 32/27 := by linarith [mul_nonneg (sq_nonneg (e-1/3)) (show 0 ≤ e+5/3 by linarith)]

theorem inward {x y : ι → ℝ} (hx : 0 < radius x) (hy : 1 ≤ radius y)
    (he : radius (x-y) ≤ 1) {C : ℝ} (hc : 6/5 ≤ C) :
    radius x * radius (unitOrder x-unitOrder y) ≤ C := by
  have hd := pow_le_pow_left₀ (radius_nonneg _) he 2
  rw [radial hx (by linarith),one_pow] at hd
  have h := inward_scalar hx.le hy hd
  exact le_of_sq_le_sq (h.trans (by nlinarith)) (by linarith)
end

section
/-! The positive integral seam has one-sided losses one and (sqrt s+1)/2. -/
variable [Nonempty ι]

theorem seam_inward {n : ι → ℕ} {j k : ℕ}
    (hc : critical (jetLength n) k) (hj : j = k ∨ j = k+1)
    (he : (j:ℝ) < radius (realOrders n)) :
    |(j:ℝ)-radius (realOrders n)| ≤ 1 ∧ 6/5 ≤ seamError ι := by
  have hl := critical_left n hc
  have lt : (k:ℝ) ≤ j := by exact_mod_cast (show k ≤ j by omega)
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩,?_⟩
  have hg : 2 ≤ Fintype.card ι := by
    by_contra hh
    obtain ⟨i,hi⟩ := Fintype.card_eq_one_iff.mp
      (show Fintype.card ι = 1 by have := Fintype.card_pos (α := ι); omega)
    have hs : radius (realOrders n) = n i := by
      unfold radius
      rw [sum_eq_single i (fun t _ ht => (ht (hi t)).elim) (fun ht => (ht (mem_univ _)).elim)]
      exact Real.sqrt_sq (Nat.cast_nonneg _)
    have hm : (k:ℝ) < n i := lt.trans_lt (he.trans_eq hs)
    have hu : (n i:ℝ) < k+1 := hs.symm.trans_lt hl
    have a : k < n i := by exact_mod_cast hm
    have b : n i < k+1 := by exact_mod_cast hu
    omega
  have hg' : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast hg
  have hr : (7:ℝ)/5 ≤ Real.sqrt (Fintype.card ι) := Real.le_sqrt_of_sq_le (by linarith)
  unfold seamError
  linarith

theorem replacement (m : α → ℕ) (n : ι → ℕ)
    (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i)
    {k j : ℕ} (hc : critical (jetLength n) k) (hj : j = k ∨ j = k+1) :
    let v := realOrders (Sum.elim m n)
    let z := realOrders (Sum.elim m (fun _ : Unit => j))
    radius v - 1 ≤ radius z ∧
      radius v * radius (collapse (unitOrder v) - unitOrder z) ≤ seamError ι := by
  intro v z
  have hR : 0 < radius (collapse v) := by
    rw [collapse_radius]; exact orders_radius _ (positive_blocks m n hm hn)
  have hd : radius (collapse v - z) = |(j:ℝ)-radius (realOrders n)| := by
    have hz : z = shifted v (j:ℝ) := by funext i; cases i <;> rfl
    rw [hz]; exact shifted_radius v (j:ℝ)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hk := critical_positive (n := n) ⟨i, hn i⟩ hc
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hy : 1 ≤ radius z := hj'.trans ((le_abs_self _).trans (coord_bound z (.inr ())))
  rw [normalized_collapse,← collapse_radius v]
  rcases le_or_gt (radius (collapse v)) (radius z) with h|h
  · exact ⟨by linarith,(outward hR h).trans (shifted_distance m n hc hj)⟩
  have hlt : (j:ℝ) < radius (realOrders n) := by
    have ht := (sq_lt_sq₀ (radius_nonneg _) hR.le).mpr h
    rw [outer_radius,outer_radius] at ht
    change radius (headBlock z)^2 + (j:ℝ)^2 <
      radius (headBlock z)^2 + radius (realOrders n)^2 at ht
    exact (sq_lt_sq₀ (Nat.cast_nonneg _) (radius_nonneg _)).mp (lt_of_add_lt_add_left ht)
  obtain ⟨hd',hc'⟩ := seam_inward hc hj hlt
  have hv := hd.le.trans hd'
  exact ⟨by linarith [(abs_le.mp ((radius_sub _ _).trans hv)).2],inward hR hy hv hc'⟩
end

end
end BiranII.Chord
