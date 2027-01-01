import EPI.OppositeOrder

/-! The two order-two initial forms in (13.5). They follow from
S₀ R₀ = Δ² + (z-y²) B₁² and the derivative on the diagonal. -/
namespace EPI.Roster.Transform
open EPI.Sextic.Sample EPI.Roster.Rect Polynomial
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] [CharZero K] {a : Contact → K}

theorem odd_scale (h : Regular a) (e : Contact) :
    let d := tangent a e
    let c := scale a e
    let b := (oddPart a).eval (a e ^ 2)
    b^2 = den a e ^ 2 * d^2 * c ∧ b = -(2*a e*d^2*c) := by
  dsimp only
  have g := odd_value a e
  have hn := h.nonzero e
  have hd := h.tangent_ne e
  have ha : (oddPart a).eval (a e ^ 2) = -(den a e ^ 2) / (2*a e) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) hn),mul_comm]
    exact g
  rw [ha,scale,show slope a e = 2*a e*tangent a e from rfl]
  constructor <;> field_simp

def unitPlus (a : Contact → K) (e : Contact) : K[X] :=
  C (tangent a e ^ 2) * (1 + C (scale a e)*X)

def unitMinus (a : Contact → K) (e : Contact) : K[X] :=
  C (a e * tangent a e ^ 2) * (1 - C (scale a e)*X)

theorem S₀_initial (h : Regular a) (e : Contact) :
    Initial 2 (unitPlus a e) (S₀ a (a e)) := by
  have hn : (C (den a e ^ 2) : K[X]) ≠ 0 := C_ne_zero.mpr (pow_ne_zero _ (h.den_ne e))
  apply (R₀_initial a e).cancel hn
  rw [zero_add,mul_comm (R₀ a (a e)),S₀_R₀]
  have b := (Initial.at_zero (at_zero (a e) (oddPart a))).pow 2
  have z := ((delta_initial a e).pow 2).add (bump_initial.mul b)
  have r :
      C (den a e ^ 2) * unitPlus a e =
      C (tangent a e * den a e)^2 + X * C ((oddPart a).eval (a e ^ 2))^2 := by
    rw [unitPlus,← map_pow C ((oddPart a).eval _),(odd_scale h e).1]
    simp only [map_pow,map_mul]
    ring
  rw [r]
  exact z

theorem S₁_initial (h : Regular a) (e : Contact) :
    Initial 2 (unitMinus a e) (S₁ a (a e)) := by
  rw [S₁_eq]
  have b := Initial.at_zero (at_zero (a e) (oddPart a))
  have z := ((y_initial (a e)).mul (S₀_initial h e)).add (bump_initial.mul b)
  have r :
      unitMinus a e = C (a e) * unitPlus a e + X * C ((oddPart a).eval (a e ^ 2)) := by
    rw [unitPlus,unitMinus,(odd_scale h e).2]
    simp only [map_mul,map_neg,map_ofNat]
    ring
  rw [r]
  exact z

end
end EPI.Roster.Transform
