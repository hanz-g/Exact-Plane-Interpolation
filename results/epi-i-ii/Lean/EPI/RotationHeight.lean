import EPI.RotationFamily

/-! Exact equivalence of the two integer Taylor thresholds with the piecewise affine inequalities. Floors at zero-length jets are retained. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Moment.Line
namespace Family

variable {r : Family} {i : ℕ} {p : ℤ}

def j (r : Family) (p : ℤ) := p+1-r.R r.n

theorem right_iff (w : i < r.a) (p : ℤ) :
    r.R (r.n-i) ≤ p ↔ (i:ℝ) < (r.j p-r.β)/r.u.σ := by
  rw [R,last_rev w,Int.floor_le_iff,lt_div_iff₀ r.u.spos,j,R,β,Int.fract]
  push_cast
  constructor <;> intro h <;> linarith

theorem fraction (w : i < r.a) :
    Int.fract (r.last (r.n-i)) = Int.fract (r.β+r.u.σ*i) := by
  rw [last_rev w,β]
  conv => rhs; arg 1; lhs; unfold Int.fract
  rw [sub_add_eq_add_sub,Int.fract_sub_intCast]

theorem Coherent.rotation (u : r.Coherent) (i : ℕ) :
    Int.fract (r.z i+1/2) = arc r.u.c r.u.ω i := by
  rw [arc,u.origin,u.turn,Int.cast_natCast,z,center]
  rw [show (r.u.τ+r.u.σ-1)*((i:ℝ)-r.n/2)+1/2 =
    1/2-(r.u.τ+r.u.σ-1)*r.n/2+(r.u.τ+r.u.σ-2)*i+((i:ℤ):ℝ) by push_cast; ring,
    Int.fract_add_intCast]

theorem Coherent.degree (u : r.Coherent) (w : i < r.a) (p v : ℤ) :
    ((r.e+total r.P i+p+v+1:ℤ):ℝ) =
      r.u.D - 1 + v + (r.j p-r.β)+Int.fract (r.β+r.u.σ*i) -
      r.u.τ*(r.u.d-i) - arc r.u.c r.u.ω i := by
  have h := congrArg (fun j : ℤ => (j:ℝ)) (u.real_total w)
  unfold R at h
  push_cast at h
  rw [← Int.self_sub_fract,← Int.self_sub_fract, fraction w,last_rev w,u.rotation] at h
  have m : (r.j p:ℝ)-r.β = p+1-r.last r.n := by
    rw [j,β,Int.fract,R]
    push_cast
    ring
  rw [u.level,δ,m]
  push_cast
  unfold z center at h
  linarith only [h]

theorem Coherent.capacity (u : r.Coherent) (w : i < r.a) (p v : ℤ) :
    Line.level r.a r.e (total r.P) r.q (r.n-i) ≤ p+v ↔
      r.u.hit (r.u.D-1+v) r.β (r.j p-r.β) i := by
  have g : r.n-i+1=r.a-i := by unfold n; omega
  have l : (↑(r.n-i):ℝ)+1 = (r.a:ℝ)-i := by
    rw [← Nat.cast_sub w.le,← g,Nat.cast_add,Nat.cast_one]
  unfold Line.level EPI.Moment.capacity
  rw [show r.a-1-(r.n-i)=i by unfold n;omega]
  rw [show ((r.q (r.n-i):ℤ)-r.e-total r.P i-1 ≤ p+v) ↔
    (r.q (r.n-i):ℤ) ≤ r.e+total r.P i+p+v+1 by omega,q,floor_compare,l,u.degree w]
  unfold Profile.hit
  push_cast
  have t := u.physical
  unfold T at *
  constructor <;> rintro ⟨x,y⟩ <;> constructor <;> linarith only [x,y,t]

end Family

end
end EPI.Moment.Rotation
