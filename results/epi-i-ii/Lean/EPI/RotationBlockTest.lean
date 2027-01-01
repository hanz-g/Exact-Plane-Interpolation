import EPI.RotationWeight

/-! Align the last rotation block by the short phase. Before the block both inequalities are automatic. Within the block a fixed arc suffices. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset

namespace Profile

def X (u : Profile) (A : ℝ) := u.L A+(1-u.D)/u.τ
def Y (u : Profile) (A : ℝ) := u.U A+(u.D+1)/u.ρ

variable {u : Profile} {β A H θ : ℝ} {k i : ℤ}

theorem choose (u : Profile) (β A : ℝ) :
    ∃ (H θ : ℝ) (k : ℤ), 0 ≤ θ ∧ θ < 1 ∧ β+u.σ*H = k ∧ H = u.Y A-(1+θ)*u.v := by
  let x := β+u.σ*(u.Y A-u.v)
  refine ⟨u.Y A-(1+Int.fract x)*u.v,Int.fract x,⌊x⌋,
    Int.fract_nonneg _,Int.fract_lt_one _,?_,rfl⟩
  have t := Int.fract_add_floor x
  have h : u.σ*u.v=1 := mul_one_div_cancel u.spos.ne'
  calc
    _ = x-Int.fract x := by
      conv => rhs; lhs; unfold x
      linear_combination -Int.fract x*h
    _ = _ := by linarith only [t]

theorem width_eq (g : H = u.Y A-(1+θ)*u.v) :
    H-u.X A = A/u.σ+(u.D-θ)*u.v-2/u.τ := by
  rw [g,X,Y,← u.length A]
  have p : u.v = 1/u.τ+1/u.ρ := u.harmonic
  linear_combination -(1+u.D)*p

theorem full_left (x : u.X A ≤ i) (β : ℝ) :
    arc u.c u.ω i ≤ u.D+A+Int.fract (β+u.σ*i)-u.τ*(u.d-i) := by
  unfold X L at x
  have h := mul_le_mul_of_nonneg_left x u.pos.le
  rw [mul_add,mul_sub,mul_div_cancel₀ _ u.pos.ne',mul_div_cancel₀ _ u.pos.ne'] at h
  have v : arc u.c u.ω i < 1 := Int.fract_lt_one _
  linarith only [v,h,Int.fract_nonneg (β+u.σ*i)]

theorem full_right (b : β+u.σ*H = k) (g : H = u.Y A-(1+θ)*u.v)
    (z : 0 ≤ θ) (y : (i:ℝ) < H+u.v) (t : H ≤ i → arc u.c u.ω i ≤ θ) :
    arc u.c u.ω i ≤ u.D+A+Int.fract (β+u.σ*i)-u.ρ*(i-u.d) := by
  have v : u.σ*u.v=1 := mul_one_div_cancel u.spos.ne'
  have p : u.ρ*(u.Y A-u.d) = A+u.D+1 := by
    rw [Y,U,show u.d+A/u.ρ+(u.D+1)/u.ρ-u.d = (A+u.D+1)/u.ρ by
      rw [add_assoc A,add_div]; ring,mul_div_cancel₀ _ u.rpos.ne']
  have r : u.D+A+Int.fract (β+u.σ*i)-u.ρ*(i-u.d) =
      θ*(u.ρ*u.v)+(u.ρ-u.σ)*(H+u.v-i)+((k:ℝ)-⌊β+u.σ*i⌋) := by
    unfold Int.fract
    linear_combination -p + b + (-u.ρ)*g + v
  have a' := mul_le_mul_of_nonneg_left (show 1 ≤ u.ρ*u.v by
    rw [← v]
    exact mul_le_mul_of_nonneg_right u.steep.le (by linarith only [u.long])) z
  have l := mul_nonneg (sub_nonneg.mpr u.steep.le) (sub_nonneg.mpr y.le)
  rw [r]
  rcases le_or_gt H (i:ℝ) with a|a
  · have e := mul_lt_mul_of_pos_left y u.spos
    have m : β+u.σ*i < ↑(k+1:ℤ) := by push_cast; linarith only [e,v,b]
    have w := Int.floor_lt.mpr m
    have q : (↑⌊β+u.σ*i⌋:ℝ) ≤ k := by exact_mod_cast (show ⌊β+u.σ*i⌋ ≤ k by omega)
    linarith only [l,q,t a,a']
  have m : β+u.σ*i < k := by linarith only [mul_lt_mul_of_pos_left a u.spos,b]
  have w := Int.floor_lt.mpr m
  have q : (↑⌊β+u.σ*i⌋:ℝ)+1 ≤ k := by exact_mod_cast (show ⌊β+u.σ*i⌋+1 ≤ k by omega)
  have j : arc u.c u.ω i < 1 := Int.fract_lt_one _
  linarith only [l,q,z,j,a']

end Profile

end
end EPI.Moment.Rotation
