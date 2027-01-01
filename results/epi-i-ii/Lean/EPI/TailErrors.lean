import EPI.TailStrip
import EPI.TailRational

/-! Exact affine errors and the quadratic cancellation (12.3), with no floating point approximations. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

structure Data (d m a b : ℤ) : Prop where
  strip : Strip d m
  large : 60000 ≤ m
  choice : Select d m a b (center d m)

def u (m a : ℤ) : ℝ := a - α*m
def v (m b : ℤ) : ℝ := b - β*m
def w (d m a : ℤ) : ℝ := ell d m a - scale m
def t (d m a b : ℤ) := width (s d m a b) (κ d m a b)
def g (d m a b : ℤ) : ℝ := (75*η d m - 6)/19 - 4*(s d m a b:ℝ)/361
def ν (d m a b : ℤ) := 3*w d m a - (κ d m a b:ℝ)
def X (m a b : ℤ) := v m b - U * u m a
def Y (d m a b : ℤ) := 2*(67*η d m-target d m a b (scale m)-G*(u m a-1))
def errorZ (d m a b : ℤ) := Y d m a b-C*X m a b

theorem errors_exact (d m a b : ℤ) :
    19*u m a = s d m a b - 14*η d m - 3*(κ d m a b:ℝ) ∧
    19*v m b = 97*η d m - 11*(s d m a b:ℝ) + 14*κ d m a b ∧
    w d m a = η d m-4*u m a := by
  unfold u v w s κ ell scale α β ell0 η
  push_cast
  refine ⟨?_,?_,?_⟩ <;> ring

theorem cancellation (d m a b : ℤ) :
    1 + (s d m a b:ℝ)*w d m a - (κ d m a b:ℝ)*(κ d m a b+1:ℝ)/2 =
      9/8 + (s d m a b:ℝ)*g d m a b - (t d m a b)^2/2 := by
  obtain ⟨a0,_,j⟩ := errors_exact d m a b
  rw [j,t,g,width]
  linear_combination (-4*(s d m a b:ℝ)/19) * a0

variable {d m a b : ℤ}

theorem Data.deficit (h : Data d m a b) :
    (δ d m a b:ℝ) =
      ((s d m a b:ℝ) - center d m)*scale m + 9/8 +
        (s d m a b:ℝ)*g d m a b - (t d m a b)^2/2 := by
  have f : center d m * scale m = (χ d m:ℝ) :=
    div_mul_cancel₀ _ (by linarith [(scale_bound h.large).1])
  have c : 2*((χ d m:ℝ)+δ d m a b) = 2+2*(ell d m a:ℝ)*s d m a b -
      (κ d m a b:ℝ)*(κ d m a b+1:ℝ) := by
    exact_mod_cast ((congrArg (2*·) (difference d m a b)).trans (index_double ..))
  have y := cancellation d m a b
  unfold w at y
  linear_combination c/2 + y + f

theorem Data.affine (h : Data d m a b) :
    0 ≤ η d m ∧ η d m ≤ 0.162278 ∧
    351.72513*η d m-24.99857 ≤ (s d m a b:ℝ) ∧
    (s d m a b:ℝ) ≤ 351.72515*η d m-22.99556 := by
  have e := η_bounds h.strip
  have q := h.choice.inside
  rw [Inside,locate h.large] at q
  have r0 := small_bounds h.strip h.large
  have i := mul_le_mul_of_nonneg_right M_bounds.1.le e.1.le
  have j := mul_le_mul_of_nonneg_right M_bounds.2.le e.1.le
  exact ⟨e.1.le,by linarith only [e.2,root_bounds.2],by linarith [N_bounds],by linarith [N_bounds]⟩

end
end EPI.Tail
