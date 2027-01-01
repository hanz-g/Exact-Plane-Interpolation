import EPI.MiddleData.Steps
import EPI.RotationProfile

/-! Independent check by whole blocks instead of concatenation. The normalized rank theorem no longer depends on this larger grid. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset
namespace Profile

variable {u : Profile} {k : ℕ}

theorem upper_v (u : Profile) : u.v < 53 := by
  rw [v,div_lt_iff₀ u.spos]
  linarith only [u.slope.1]

theorem window (e : 0.38+u.σ ≤ u.ω) (b : u.v ≤ (k:ℝ)+1) :
    (Grid.first k:ℝ) ≤ 1000000*u.ω := by
  have q : (↑(1000000/(k+1):ℕ):ℝ)*(k+1) ≤ 1000000 := by
    exact_mod_cast Nat.div_mul_le_self 1000000 (k+1)
  have y : 1 ≤ ((k:ℝ)+1)*u.σ := (div_le_iff₀ u.spos).mp b
  have z : (↑(1000000/(k+1):ℕ):ℝ) ≤ 1000000*u.σ := by
    apply (mul_le_mul_iff_left₀ (show (0:ℝ)<k+1 by positivity)).mp
    linarith only [q,y]
  unfold Grid.first
  push_cast
  exact max_le (by linarith only [u.turn.1]) (by linarith only [z,e])

theorem estimate_full_grid (e : 0.38+u.σ ≤ u.ω) (l : 16 ≤ k) (a : k ≤ 53)
    (b : u.v ≤ (k:ℝ)+1) (c t : ℝ) (r : t ≤ 1) :
    k*(t-0.26)+2/u.τ ≤ (hits k c u.ω t:ℝ) := by
  have d : 1000000*u.ω ≤ ↑(463000:ℕ) := by
    push_cast
    linarith only [u.turn.2]
  have g := Grid.steps k l a u.ω (window e b) d
  have f : 0 ≤ Grid.error k := by
    unfold Grid.error
    have i : (16:ℝ) ≤ k := by exact_mod_cast l
    linarith
  have p := g.bound (by omega) f c t r
  have y : 2/u.τ ≤ 0.841 := by
    rw [div_le_iff₀ u.pos]
    linarith only [u.ratio.1]
  unfold Grid.error at p
  linarith only [y,p]

end Profile

end
end EPI.Moment.Rotation
