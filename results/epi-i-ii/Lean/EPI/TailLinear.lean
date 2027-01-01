import EPI.TailBox

/-! Enclose the three error coefficients by rational affine inequalities before solving the two rows. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

variable {E S K T F V W D Q H P : ℝ}

structure Linear (E S K T F V W D Q H P : ℝ) : Prop extends Box E S K T F V W D where
  tau : -0.001 ≤ Q - (V-2.39102*F) ∧ Q - (V-2.39102*F) ≤ 0.001
  mass : -0.001 ≤ H - 2*(67*E-D+3.3244*(F-1)) ∧ H - 2*(67*E-D+3.3244*(F-1)) ≤ 0.001
  rate : -0.001 ≤ P - (H-1.96669*Q) ∧ P - (H-1.96669*Q) ≤ 0.001

theorem linearize (b : Box E S K T F V W D) (t0 : -19 ≤ T) (t1 : T ≤ 32) :
    Linear E S K T F V W D (V-U*F) (2*(67*E-D-G*(F-1)))
      (2*(67*E-D-G*(F-1))-C*(V-U*F)) := by
  have h := b
  obtain ⟨i,j,k,l,f,v,w,d⟩ := h
  have g : |F| ≤ 7 := by rw [abs_le];constructor <;> linarith
  have u : |U-2.39102| ≤ 0.000002 := by
    rw [abs_le];constructor <;> linarith only [ratio_bounds]
  have a := mul_le_mul u g (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at a
  have x : -0.001 ≤ (V-U*F)-(V-2.39102*F) ∧ (V-U*F)-(V-2.39102*F) ≤ 0.001 := by
    constructor <;> linarith only [a]
  have A : |V-U*F| ≤ 37 := by
    rw [abs_le]
    constructor <;> linarith only [x,i,j,k,l,f,v,t0,t1]
  have s : |F-1| ≤ 8 := by rw [abs_le] at g ⊢;constructor <;> linarith only [g]
  have B : |G+3.3244| ≤ 0.000001 := by
    rw [abs_le];constructor <;> linarith only [slope_bounds]
  have p := mul_le_mul B s (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at p
  have r : |C-1.96669| ≤ 0.00001 := by
    rw [abs_le];constructor <;> linarith only [multiple_bounds]
  have z := mul_le_mul r A (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at z
  refine ⟨b,x,?_,?_⟩
  · constructor <;> linarith only [p]
  · constructor <;> linarith only [z]

end
end EPI.Tail
