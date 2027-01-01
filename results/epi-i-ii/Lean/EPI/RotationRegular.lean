import EPI.RotationWrap

/-! The complete lower comparison at all levels of width at least half a period. There are no end-of-interval error terms. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset

namespace Profile

variable {u : Profile} {H t A β : ℝ} {s : Finset ℤ}

theorem wrap_length (f : u.Wrap β A H t) :
    H+u.v-(u.L A-u.D/u.τ) = A/u.σ+(u.D+u.σ/u.τ-u.γ*t)*u.v := by
  have p : u.v*u.σ = 1 := one_div_mul_cancel u.spos.ne'
  have q : u.v*u.σ/u.τ = 1/u.τ := by rw [p]
  have b : u.γ*u.v = 1/u.ρ := by
    rw [γ,v]
    have := u.rpos
    have := u.spos
    field_simp
  have l : u.v = 1/u.τ+1/u.ρ := u.harmonic
  rw [← u.length A,f.2.1]
  have z : u.ρ*(u.γ*u.v)=1 := by rw [b,mul_one_div_cancel u.rpos.ne']
  linear_combination -q + (1-u.D)*l + (u.D-1)*b + (u.U A-H)*z

theorem regular (f : ∀ i ∈ s, u.hit (u.D-1) β A i) (b : 1/2 ≤ A) :
    (#s:ℤ) ≤ ⌈A/u.σ⌉ := by
  obtain ⟨H,t,g⟩ := u.wraps β A
  have x : Inside s (u.L A-u.D/u.τ) (H+u.v) := by
    intro i w
    have h := at_first (f i w)
    rw [sub_add_cancel] at h
    exact ⟨h.le,(wrap_bounds g (f i w)).1⟩
  have y : ∀ i ∈ s, ⌈H⌉ ≤ i → arc u.c u.ω i ≤ t :=
    fun i w e => (wrap_bounds g (f i w)).2 (Int.ceil_le.mp e)
  have p : u.v/2 ≤ A/u.σ := by
    rw [v,div_right_comm]
    exact div_le_div_of_nonneg_right b u.spos.le
  have v := u.long
  have z := wrap_length g
  have a := u.speed
  have r := u.narrow
  have c := u.high
  rcases lt_or_ge t u.ω with l|l
  · apply x.pairs v p (pair u.turn.1 u.turn.2 l y)
    rw [z]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (by linarith only [c,r,mul_nonneg (show 0 ≤ u.γ by linarith) g.2.2.1]) (by linarith)) _
  rcases lt_or_ge t (1/2) with k|k
  · have j := mul_le_mul a (u.turn.1.trans l) (by norm_num) (by linarith)
    apply x.triples v p (triple u.turn.1 u.turn.2 k.le y)
    rw [z]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (by linarith only [c,r,j]) (by linarith)) _
  have j := mul_le_mul a k (by norm_num) (by linarith)
  apply x.short (by linarith)
  rw [z]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
    (by linarith only [c,r,j]) (by linarith))

end Profile

end
end EPI.Moment.Rotation
