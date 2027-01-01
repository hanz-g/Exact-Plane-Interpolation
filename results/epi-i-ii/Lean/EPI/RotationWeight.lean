import EPI.RotationEstimate
import EPI.RotationMerge

/-! Use just one of the two candidate block lengths to pay for both roundings in the count, including when the unrestricted interval is empty. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset

namespace Profile

variable {u : Profile} {s : Finset ℤ} {H X θ A : ℝ}

theorem weighted (e : 0.38+u.σ ≤ u.ω) (r : θ ≤ 1)
    (d : H-X = A/u.σ + (u.D-θ)*u.v - 2/u.τ)
    (g : ∀ i : ℤ, X ≤ i → (i:ℝ) < H+u.v →
        (H ≤ i → arc u.c u.ω i ≤ θ) → i ∈ s) :
    ⌈A/u.σ⌉ ≤ (#s:ℤ) := by
  obtain ⟨k,l,b,v,t⟩ := u.length_choice H r
  have a := u.long
  have x := count_block (by linarith only [a]) v g
  have y := estimate e l b (u.c+u.ω*⌈H⌉) θ r
  have q : (⌈H⌉:ℝ)-⌈X⌉+(hits k (u.c+u.ω*⌈H⌉) u.ω θ:ℝ) ≤ (#s:ℝ) := by
    have w := Int.cast_le (R:=ℝ) |>.mpr x
    push_cast at w
    exact w
  have z := mul_le_mul_of_nonneg_right u.level.1 (show 0 ≤ u.v by linarith only [a])
  have p : u.σ*u.v=1 := mul_one_div_cancel u.spos.ne'
  rw [Int.ceil_le, Int.cast_natCast]
  linarith only [a,d,y,t,q,z,p,Int.ceil_lt_add_one X]

end Profile

end
end EPI.Moment.Rotation
