import EPI.TailLinear

/-! First row of the error table for m between 60000 and 199999. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

structure Caps where
  u : ℝ
  v : ℝ
  w : ℝ
  X : ℝ
  Y : ℝ
  XY : ℝ
  Z : ℝ
  nu : ℝ

def first : Caps := ⟨4.7,18,19,22,23.3,44,64,18.3⟩
def second : Caps := ⟨6.8,27,27,36.3,34.3,70,104,30⟩

structure Fits (F V W Q H P K : ℝ) (c : Caps) : Prop where
  fast : |F| < c.u
  slow : |V| < c.v
  base : |W| < c.w
  ratio : |Q| < c.X
  mass : |H| < c.Y
  gap : |Q-H| < c.XY
  rate : |P| < c.Z
  slowDegree : |3*W-K| < c.nu

variable {E S K T F V W D Q H P : ℝ}

set_option maxHeartbeats 1200000 in
theorem narrow_row (a : Linear E S K T F V W D Q H P)
    (p : -19 ≤ T) (r : T ≤ 19) : Fits F V W Q H P K first := by
  obtain ⟨⟨i,j,k,l,f,v,w,d⟩,x,y,z⟩ := a
  constructor <;> simp only [first,abs_lt] <;> constructor <;> linarith

end
end EPI.Tail
