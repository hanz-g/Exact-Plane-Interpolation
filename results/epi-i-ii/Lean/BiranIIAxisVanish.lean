import BiranIIExceptional

/-! Local Hartogs on the smooth surface: the formal axis detects division by x. -/
namespace BiranII
open Module
noncomputable section
variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  (T : Frame K A) (p : A →ₐ[K] K)

theorem axis_coeff (a : A) (j : ℕ) :
    PowerSeries.coeff j (chartMove T p (0,1) a) = p ((T.Y^j) a) / j.factorial := by
  rw [chartMove,exp_coeff,show direction T (0,1) = T.Y by simp [direction]]

theorem axis_vanish_x : chartMove T p (0,1) (centerFun p T.x) = 0 := by
  ext j
  cases j with
  | zero =>
    rw [chart_origin,map_zero]
    exact (mem_atPoint _).mp (center_mem p _)
  | succ j =>
    rw [axis_coeff,map_zero,pow_succ,mul_apply_eq_comp]
    have h : T.Y (centerFun p T.x) = 0 := by
      rw [centerFun,map_sub,T.yx,derivation_constant _ T.hy,sub_zero]
    rw [h,map_zero,map_zero,zero_div]

theorem axis_closed {a : A} (ha : chartMove T p (0,1) a = 0) :
    chartMove T p (0,1) (T.Y a) = 0 := by
  ext j
  rw [axis_coeff,map_zero]
  have e := axis_coeff T p a (j+1)
  rw [ha,map_zero,pow_succ,mul_apply_eq_comp] at e
  rw [(div_eq_zero_iff.mp e.symm).resolve_right (factorial_cast_ne K _),zero_div]
end
end BiranII
