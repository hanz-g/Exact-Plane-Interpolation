import EPI.SexticTransverse

/-! Choose one plane velocity per node, common to its two branches.
A degree-eighteen quotient cancels the top two terms after reparametrizing. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K]

def solve (a b x y : K) : K × K :=
  ((x*gy b - y*gy a) / D a b, (gx a*y - gx b*x) / D a b)

theorem solve_pair {a b : K} (h : D a b ≠ 0) (x y : K) :
    gx a * (solve a b x y).1 + gy a * (solve a b x y).2 = x ∧
    gx b * (solve a b x y).1 + gy b * (solve a b x y).2 = y := by
  dsimp only [solve]
  constructor <;> rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_eq_iff h] <;>
    unfold D <;> ring

theorem small_quotient (p : K[X]) (hp : p.natDegree = 20) :
    p.divX.divX.natDegree ≤ 18 ∧ (p - p.divX.divX * X^2).natDegree ≤ 1 := by
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_divX,coeff_divX]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have e : p - p.divX.divX * X^2 = C (p.divX.coeff 0)*X + C (p.coeff 0) := by
    linear_combination -(divX_mul_X_add p) - X * (divX_mul_X_add p.divX)
  rw [e]
  exact (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans_eq natDegree_X)
    (by simp))

variable [CharZero K] [IsAlgClosed K]

def B (c : K) := (product (param c)).divX.divX

theorem B_degree (c : K) :
    (B c).natDegree ≤ 18 ∧ (product (param c) - B c * X^2).natDegree ≤ 1 :=
  small_quotient _ (product_degree _)

def goalValue (c : K) (e : Contact) := (B c).eval (param c e) / W (coords K e)

def velocity (c : K) (p : Pair) :=
  solve (coords K (side p false)) (coords K (side p true))
    (goalValue c (side p false)) (goalValue c (side p true))

theorem velocity_spec (c : K) (e : Contact) :
    W (coords K e) * (gx (coords K e) * (velocity c (pairOf e)).1 +
    gy (coords K e) * (velocity c (pairOf e)).2) = (B c).eval (param c e) := by
  rw [mul_comm,← eq_div_iff (w_ne K e)]
  have z := solve_pair (transverse K (pairOf e))
    (goalValue c (side (pairOf e) false)) (goalValue c (side (pairOf e) true))
  rcases e with ⟨g,i,_ | _⟩
  · exact z.1
  exact z.2

def moving (c r : K) (i : Fin 10) :=
  site K (unpair i) + r • velocity c (unpair i)

theorem moving_at (c r : K) (e : Contact) :
    moving c r (number e) = site K (pairOf e) + r • velocity c (pairOf e) := by
  rw [moving,unpair_number]

def rhs (c l : K) := B c + C l * product (param c)

def residual (c l : K) (p : Pair) :=
  rhs c l - W (T c) * (gx (T c) * C (velocity c p).1 + gy (T c) * C (velocity c p).2)

theorem residual_at (c l : K) (e : Contact) :
    (residual c l (pairOf e)).eval (param c e) = 0 := by
  simp only [residual,rhs,W,gx,gy,eval_sub,eval_add,eval_mul,eval_neg,eval_C,eval_pow,
    eval_one,eval_ofNat,at_branch,param_eval,mul_zero,add_zero]
  exact sub_eq_zero.mpr (velocity_spec c e).symm

end
end EPI.Roster.Direct
