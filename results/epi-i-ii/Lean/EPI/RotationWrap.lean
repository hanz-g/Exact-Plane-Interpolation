import EPI.RotationAperture

/-! Locate one period of the short-end fractional part. Beyond its start the passing long phase is bounded by a constant, and beyond its end there are no passes. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset

namespace Profile

variable {u : Profile} {H t A β : ℝ} {i : ℤ}

def Wrap (u : Profile) (β A H t : ℝ) : Prop :=
  (∃ n : ℤ, β+u.σ*H = n) ∧ t = u.D-1-u.ρ*(H-u.U A) ∧ 0 ≤ t ∧ t < u.ρ*u.v

theorem wraps (u : Profile) (β A : ℝ) : ∃ H t, u.Wrap β A H t := by
  let x := u.U A + (u.D-1)/u.ρ
  let n := ⌊β+u.σ*x⌋
  let H := ((n:ℝ)-β)/u.σ
  have q : β+u.σ*H = n := by unfold H; rw [mul_div_cancel₀ _ u.spos.ne']; ring
  have a : H ≤ x := (mul_le_mul_iff_right₀ u.spos).mp (by
    have f : (n:ℝ) ≤ β+u.σ*x := Int.floor_le _
    linarith only [q,f])
  have b : x < H+u.v := (mul_lt_mul_iff_right₀ u.spos).mp (by
    rw [mul_add u.σ H,v,mul_one_div_cancel u.spos.ne']
    have f : β+u.σ*x < n+1 := Int.lt_floor_add_one _
    linarith only [q,f])
  have c : u.ρ*(x-H) = u.D-1-u.ρ*(H-u.U A) := by
    unfold x
    rw [mul_sub,mul_add,mul_div_cancel₀ _ u.rpos.ne']
    ring
  exact ⟨H,_,⟨n,q⟩,c,mul_nonneg u.rpos.le (sub_nonneg.mpr a),
    mul_lt_mul_of_pos_left (by linarith only [b]) u.rpos⟩

theorem wrap_bounds (f : u.Wrap β A H t) (z : u.hit (u.D-1) β A i) :
    (i:ℝ) < H+u.v ∧ (H ≤ (i:ℝ) → arc u.c u.ω i ≤ t) := by
  obtain ⟨⟨n,g⟩,rfl,_,q⟩ := f
  have p := at_last z
  have a : 0 ≤ arc u.c u.ω i := Int.fract_nonneg _
  constructor
  · by_contra! k
    have l : ((n+1:ℤ):ℝ) ≤ β+u.σ*i := by
      have y := mul_le_mul_of_nonneg_left k u.spos.le
      rw [mul_add u.σ H,v,mul_one_div_cancel u.spos.ne'] at y
      push_cast
      linarith only [y,g]
    have m := Int.floor_mono l
    rw [Int.floor_intCast] at m
    have j : (n:ℝ)+1 ≤ ↑⌊β+u.σ*i⌋ := by exact_mod_cast m
    have e := mul_nonneg (sub_nonneg.mpr u.steep.le) (sub_nonneg.mpr k)
    have h : u.σ*u.v=1 := mul_one_div_cancel u.spos.ne'
    unfold Int.fract at p
    linarith only [p,a,q,e,j,g,h]
  intro k
  have m := Int.floor_mono (show (n:ℝ) ≤ β+u.σ*i by
    rw [← g]; exact add_le_add_right (mul_le_mul_of_nonneg_left k u.spos.le) _)
  rw [Int.floor_intCast] at m
  have j : (n:ℝ) ≤ ↑⌊β+u.σ*i⌋ := by exact_mod_cast m
  have e := mul_nonneg (sub_nonneg.mpr u.steep.le) (sub_nonneg.mpr k)
  unfold Int.fract at p
  linarith only [p,e,j,g]

end Profile

end
end EPI.Moment.Rotation
