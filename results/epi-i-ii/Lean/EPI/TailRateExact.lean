import EPI.TailRate

/-! The exact speed, gap and target identities with all terms of order 1/a retained. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

variable {d m a b : ℤ}
variable {z : ℝ}

theorem Data.adjusted (h : Data d m a b) (z : ℝ) :
    mass a b z = 9 + 2*((e d m:ℝ)-target d m a b (scale m))/((a:ℝ)-1) +
      err d m a b z / a := by
  have i := h.a_bounds.1
  have j := h.b_bounds.1
  have u : (a:ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  rw [← mass_ideal d m (by omega : 0 < a) (by omega : 0 < b),err,mass,mass]
  field_simp
  ring

theorem Data.mass_exact (h : Data d m a b) (z : ℝ) :
    (a:ℝ)*(mass a b z - R) =
      Y d m a b + Y d m a b / ((a:ℝ)-1) + err d m a b z := by
  have i : (2290:ℝ) < a := by exact_mod_cast h.a_bounds.1
  have p : (0:ℝ) < a := by linarith
  have q : (0:ℝ) < (a:ℝ)-1 := by linarith
  rw [h.adjusted z,← error_first,R]
  field_simp
  ring

theorem Data.loss_exact (h : Data d m a b) (z : ℝ) :
    2*(a:ℝ)*(target d m a b (scale m)-Δ d m a b z) =
      ((a:ℝ)-1)*err d m a b z := by
  have i : (2290:ℝ) < a := by exact_mod_cast h.a_bounds.1
  have p : (0:ℝ) < a := by linarith
  have q : (0:ℝ) < (a:ℝ)-1 := by linarith
  rw [Δ,h.adjusted z]
  field_simp
  ring

theorem Data.rate_exact (h : Data d m a b) (z : ℝ) :
    (a:ℝ)*τ a b ^ 2*(z-Z) =
      errorZ d m a b + Y d m a b / ((a:ℝ)-1) -
        Z*X m a b^2 / a + err d m a b z := by
  have p : (2290:ℝ)<a := by exact_mod_cast h.a_bounds.1
  have r : (a:ℝ) ≠ 0 := by linarith
  have g := h.mass_exact z
  unfold mass at g
  have x := ratio_exact (by have := h.a_bounds.1;omega : 0 < a) b m
  have e : Z*X m a b^2 / (a:ℝ) = Z*a*(τ a b-U)^2 := by
    rw [← x,div_eq_iff r]
    ring
  rw [e,errorZ,C_eq,← x]
  linear_combination g - (a:ℝ)*Z_eq

end
end EPI.Tail
