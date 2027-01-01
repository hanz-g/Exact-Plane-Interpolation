import EPI.RotationFive

/-! A common comparison on the two sides of the last jet. The two affine bounds meet at d and have harmonic width A/σ. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset

structure Profile where
  τ : ℝ
  σ : ℝ
  ρ : ℝ
  d : ℝ
  D : ℝ
  c : ℝ
  ω : ℝ
  ratio : 2.38 ≤ τ ∧ τ ≤ 2.403
  slope : 0.019 ≤ σ ∧ σ ≤ 0.060
  steep : σ < ρ
  harmonic : 1/σ = 1/τ + 1/ρ
  turn : 0.399 ≤ ω ∧ ω ≤ 0.463
  level : 0.261+σ ≤ D ∧ D ≤ 0.339+σ

namespace Profile

variable (u : Profile)

def hit (C β A : ℝ) (i : ℤ) : Prop :=
  arc u.c u.ω i ≤ C + A + Int.fract (β + u.σ*i) - u.τ*(u.d-i) ∧
  arc u.c u.ω i ≤ C + A + Int.fract (β + u.σ*i) - u.ρ*(i-u.d)

def v := 1/u.σ
def γ := u.σ/u.ρ
def L (A : ℝ) := u.d-A/u.τ
def U (A : ℝ) := u.d+A/u.ρ

theorem pos : 0 < u.τ := by linarith only [u.ratio.1]
theorem spos : 0 < u.σ := by linarith only [u.slope.1]
theorem rpos : 0 < u.ρ := u.spos.trans u.steep
theorem high : u.D ≤ 0.399 := by linarith only [u.slope.2,u.level.2]
theorem low : 0.28 ≤ u.D := by linarith only [u.slope.1,u.level.1]
theorem long : 16 ≤ u.v := by
  rw [v,le_div_iff₀ u.spos]
  linarith only [u.slope.2]
theorem id : u.γ = 1-u.σ/u.τ := by
  have h := congrArg (u.σ * ·) u.harmonic
  rw [mul_add,mul_one_div_cancel u.spos.ne',mul_one_div,mul_one_div] at h
  unfold γ
  linarith only [h]
theorem narrow : u.σ/u.τ ≤ 0.026 := by
  rw [div_le_iff₀ u.pos]
  linarith only [u.slope.2,u.ratio.1]
theorem speed : 0.97 ≤ u.γ := by rw [u.id]; linarith only [u.narrow]
theorem length (A : ℝ) : u.U A-u.L A = A/u.σ := by
  have h := congrArg (A * ·) u.harmonic
  rw [mul_add,mul_one_div,mul_one_div,mul_one_div] at h
  unfold U L
  linarith only [h]

end Profile

end
end EPI.Moment.Rotation
