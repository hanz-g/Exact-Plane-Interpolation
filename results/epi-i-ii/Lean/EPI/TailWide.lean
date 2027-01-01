import EPI.TailNarrow

/-! Second row, including both corrected choices, and the joint table. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

variable {E S K T F V W D Q H P : ℝ}

set_option maxHeartbeats 1200000 in
theorem wide_row (a : Linear E S K T F V W D Q H P)
    (p : -19 ≤ T) (r : T ≤ 32) : Fits F V W Q H P K second := by
  obtain ⟨⟨i,j,k,l,f,v,w,d⟩,x,y,z⟩ := a
  constructor <;> simp only [second,abs_lt] <;> constructor <;> linarith

variable {d m a b : ℤ}

def caps (m : ℤ) := if m < 200000 then first else second

theorem Data.table (h : Data d m a b) :
    Fits (u m a) (v m b) (w d m a) (X m a b) (Y d m a b) (errorZ d m a b) (κ d m a b)
      (caps m) := by
  have t := h.round_bound
  have eq : bound m ≤ 32 := by unfold bound;split <;> norm_num
  have z := linearize h.box t.1 (t.2.le.trans eq)
  unfold bound at t
  unfold caps
  split_ifs at t ⊢
  · exact narrow_row z t.1 t.2.le
  · exact wide_row z t.1 t.2.le

end
end EPI.Tail
