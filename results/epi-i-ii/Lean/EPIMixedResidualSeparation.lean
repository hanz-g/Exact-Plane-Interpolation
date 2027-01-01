import EPIMixedFirstVariation

/-! Choose between two adjacent rows before taking the limit. The input Euler term is unrestricted. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail Filter Topology

def Data.tf (y : Data) (P : Powers) := y.e+9*P.a-P.b
def Data.ts (y : Data) (P : Powers) := P.b-P.a-y.x

def wide (x : ℝ) : Prop := ell0/2 ≤ |x-14*ell0| ∧ ell0/2 ≤ |x-3*ell0|

theorem next_wide (x : ℝ) : wide x ∨ wide (x+ell0) := by
  by_cases t : wide x
  · exact Or.inl t
  right
  unfold wide at *
  push Not at t
  rw [le_abs,le_abs]
  by_cases h : ell0/2 ≤ |x-14*ell0|
  · have b := abs_lt.mp (t h)
    exact ⟨Or.inr (by linarith [ell_pos]),Or.inl (by linarith)⟩
  · have b := abs_lt.mp (lt_of_not_ge h)
    exact ⟨Or.inl (by linarith),Or.inl (by linarith [ell_pos])⟩

open Classical in
def Data.which (y : Data) (m w : ℝ) : Bool :=
  if wide (w/m + y.offset m false * ell0) then false else true

theorem Data.wide (y : Data) (m w : ℝ) :
    wide (w/m + y.offset m (y.which m w) * ell0) := by
  unfold which
  split
  · assumption
  · rename_i t
    rw [step_one,add_mul,one_mul,← add_assoc]
    exact (next_wide _).resolve_left t

variable {ι : Type*} {l : Filter ι} {y : ι → Data} {m : ι → ℝ}

variable {P : ι → Powers}

theorem Tends.tf (h : Tends l y m) (g : Near l P m) :
    Tendsto (fun i => (y i).tf (P i) / m i) l (𝓝 (14*ell0)) := by
  rw [← leading.2.1]
  simpa only [Data.tf,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
    sub_div,add_div,mul_div_assoc] using (h.e.add (g.a.const_mul 9)).sub g.b

theorem Tends.ts (h : Tends l y m) (g : Near l P m) :
    Tendsto (fun i => (y i).ts (P i) / m i) l (𝓝 (3*ell0)) := by
  rw [← leading.2.2.1]
  simpa only [Data.ts,Int.cast_sub,sub_div] using (g.b.sub g.a).sub h.x

end
end EPI.Mixed
