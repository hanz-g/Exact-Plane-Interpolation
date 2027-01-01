import EPI.RotationRegular

/-! Switch the fourth lift only when the smaller phase fails just below the bottom level. That failure forces a narrow arc at the new first level. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset

namespace Profile

variable {u : Profile} {β : ℝ} {i : ℤ}

def Close (u : Profile) (β : ℝ) (k : ℤ) : Prop :=
  -(u.D-β) ≤ β+u.σ*u.d-k ∧ β+u.σ*u.d-k ≤ 0.026*(u.D-β)

theorem close (g : u.hit (u.D-1) β (-β) i) :
    ∃ k, u.Close β k := by
  have p : 0 ≤ arc u.c u.ω i := Int.fract_nonneg _
  have h : 0 < u.D-β := by linarith only [extra g]
  let k := ⌊β+u.σ*i⌋+1
  refine ⟨k,?_⟩
  have a : β+u.σ*u.d-k = Int.fract (β+u.σ*i)-1+u.σ*(u.d-i) := by
    unfold Int.fract k
    push_cast
    ring
  unfold Close
  rw [a]
  constructor
  · rcases le_total u.d (i:ℝ) with w|w
    · have c := mul_nonneg (sub_nonneg.mpr u.steep.le) (sub_nonneg.mpr w)
      linarith only [g.2,p,c]
    · have c := mul_nonneg (add_nonneg u.pos.le u.spos.le) (sub_nonneg.mpr w)
      linarith only [g.1,p,c]
  have e : u.d-i < (u.D-β)/u.τ := by
    rw [lt_div_iff₀ u.pos]
    linarith only [(bound g).1]
  have y := mul_le_mul_of_nonneg_left e.le u.spos.le
  rw [← mul_div_assoc,mul_comm u.σ (u.D-β), mul_div_assoc] at y
  have z := mul_le_mul_of_nonneg_left u.narrow h.le
  linarith only [y,z,Int.fract_lt_one (β+u.σ*i)]

theorem near_arc {k : ℤ} (l : 0.345 ≤ β) (g : u.Close β k)
    (z : u.hit (u.D-1) (β+1/2) (1/2-β) i) : arc u.c u.ω i ≤ 0.056 := by
  have d : u.D-β ≤ 0.054 := by linarith only [u.high,l]
  have a : u.d-i ≤ 1 := by
    by_contra! e
    have t := mul_le_mul_of_nonneg_left e.le u.pos.le
    linarith only [t,(bound z).1,u.ratio.1,d]
  have b := mul_le_mul_of_nonneg_left a u.spos.le
  have m : (k:ℝ) ≤ β+1/2+u.σ*i := by linarith only [g.1,b,d,u.slope.2]
  have j : (k:ℝ) ≤ ↑⌊β+1/2+u.σ*i⌋ := by exact_mod_cast Int.le_floor.mpr m
  unfold hit Int.fract at z
  rcases le_total (i:ℝ) u.d with w|w
  · have c := mul_nonneg (add_nonneg u.pos.le u.spos.le) (sub_nonneg.mpr w)
    linarith only [z.1,c,g.2,j,d]
  have c := mul_nonneg (sub_nonneg.mpr u.steep.le) (sub_nonneg.mpr w)
  linarith only [z.2,c,g.2,j,d]

theorem sparse {k : ℤ} {s : Finset ℤ} (l : 0.345 ≤ β) (b : β ≤ 0.445)
    (g : u.Close β k) (f : ∀ i ∈ s, u.hit (u.D-1) (β+1/2) (1/2-β) i) :
    (#s:ℤ) ≤ ⌈(1/2-β)/u.σ⌉ := by
  let r := u.D-1+(1/2-β)+1
  have x : Inside s (u.d-r/u.τ) (u.d+r/u.ρ) := fun i w =>
    ⟨(around (f i w)).1.le,(around (f i w)).2⟩
  have v : β ≤ u.D := by linarith only [g.1,g.2]
  apply x.sparse (div_nonneg (by linarith) u.spos.le) _ u.turn.1 u.turn.2
    (fun i w => near_arc l g (f i w))
  rw [u.width,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ u.spos.le
  unfold r
  linarith only [u.high,v]

end Profile

end
end EPI.Moment.Rotation
