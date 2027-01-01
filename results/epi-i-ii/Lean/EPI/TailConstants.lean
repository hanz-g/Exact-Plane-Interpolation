import EPI.TailAdjacent

/-! Rationalize the eight constants in Q(√10) once. Every certified constant bound then uses a single linear comparison. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

def r : ℝ := Real.sqrt 10
def α := (45-14*r)/19
def β := (97*r-305)/19
def ell0 := (75*r-237)/19
def A := (55+19*r)/27
def B := (155+38*r)/27
def U := (-29+19*r)/13
def G := (-3040+893*r)/65
def R := 9+2*G
def Z := (-575+228*r)/355
def C := 26-38*r/5
def M := (4750+1501*r)/27
def N := (760+247*r)/54

theorem square : r^2 = 10 := Real.sq_sqrt (by norm_num)
theorem root_bounds : 3.16227766016 < r ∧ r < 3.16227766017 := by
  constructor
  · exact (sq_lt_sq₀ (by norm_num) (show 0 ≤ r from Real.sqrt_nonneg _)).mp (by rw [square]; norm_num)
  · exact (sq_lt_sq₀ (show 0 ≤ r from Real.sqrt_nonneg _) (by norm_num)).mp (by rw [square]; norm_num)

theorem U_eq : U*α = β := by
  unfold U α β
  linear_combination -14/13 * square

theorem G_eq : G*α = 67*r-212 := by
  unfold G α
  linear_combination -658/65 * square

theorem Z_eq : Z*U^2 = R := by
  unfold Z U R G
  linear_combination (361*(228*r-1271)/59995) * square

theorem C_eq : C = 2*Z*U := by
  unfold Z U C
  linear_combination -8664/4615 * square

theorem A_eq : A*ell0 = α := by
  unfold A α ell0
  linear_combination 25/9 * square

theorem B_eq : B*ell0 = β := by
  unfold B β ell0
  linear_combination 50/9 * square

theorem M_eq : M*ell0 = r := by
  unfold M ell0
  linear_combination 1975/9 * square

theorem N_eq : N*ell0 = (10-3*r)/2 := by
  unfold N ell0
  linear_combination 325/18 * square

end
end EPI.Tail
