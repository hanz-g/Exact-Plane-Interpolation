import EPIPaperIEffectiveTenCenters
import EPIMixedSpeedWindow

/-! Choose the split after the lattice crossing, with arbitrarily large reduced denominator -/
namespace EPI.Mixed.Effective
noncomputable section
set_option autoImplicit false
open EPI.Tail
open Finset
universe u


inductive Row where
  | all
  | large
  deriving DecidableEq

namespace Row

def L : Row → ℝ
  | all => 889
  | large => 4450

def v : Row → ℝ
  | all => 0.00000000009001
  | large => 0.000001807

def B : Row → ℝ
  | all => 0.00000000506
  | large => 0.000102

def mean : Row → ℝ
  | all => 99999
  | large => 500000

def rho : Row → ℝ
  | all => 0.000003
  | large => 0.000425

def target (j : Row) (f : ℝ) := if j = all ∧ f ≤ 4 then (0.838:ℝ) else 0.741

theorem targets (j : Row) (f : ℝ) : 0.741 ≤ j.target f ∧ j.target f ≤ 0.838 := by
  unfold target
  split <;> norm_num

end Row

def center (y : Data) (P : Powers) (T : ℝ) :=
  (9+2*((y.e-T)/((P.a:ℝ)-1))) / P.ratio^2

theorem realize (y : Data) (P : Powers) (a : 1 < (P.a:ℝ))
    (b : 2.37 ≤ P.ratio) (c : P.ratio ≤ 2.412) (T : ℝ) (N : ℕ) :
    ∃ z : ℚ, N < z.den ∧ 0 < z-center y P T ∧ z-center y P T < 0.000000001/P.a ∧
      T-0.00000001 < y.nominal P z ∧ y.nominal P z < T := by
  have p : 0 < (P.a:ℝ) := by linarith only [a]
  have q : 0 < P.ratio := by linarith only [b]
  have v := sub_pos.mpr a
  obtain ⟨z,x,g,d⟩ := large_denominator
    (lt_add_of_pos_right (center y P T) (show 0 < (0.000000001:ℝ)/P.a by positivity)) N
  have l := sub_pos.mpr x
  have u : z-center y P T < 0.000000001/P.a := by linarith only [g]
  have hb := (lt_div_iff₀ p).mp u
  have s : y.nominal P z = T -
      ((z-center y P T)*((P.a:ℝ)-1))*P.ratio^2/2 := by
    unfold Data.nominal center
    field_simp
    ring
  have bnd : P.ratio^2 < 20 := by nlinarith only [q,c]
  have t : (z-center y P T)*((P.a:ℝ)-1) < 0.000000001 := by linarith only [l,hb]
  refine ⟨z,d,l,u,?_,?_⟩
  · rw [s]
    linarith only [mul_lt_mul_of_pos_right t (sq_pos_of_pos q),bnd]
  rw [s]
  exact sub_lt_self _ (by positivity)

end
end EPI.Mixed.Effective
