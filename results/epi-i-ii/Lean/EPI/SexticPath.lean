import EPI.SexticLine
import EPI.SexticVelocity

/-! Polynomial paths through all twenty moving branches. The free scalar
l changes the first-order pullback of the sextic, keeping the sites fixed. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

def sw (c : K) := scaleR (T c) * W (T c)
def sx (c : K) := scaleR (T c) * Ux (T c)
def sy (c : K) := scaleR (T c) * Uy (T c)

def dx (c l : K) (p : Pair) :=
  sw c * C (velocity c p).1 + 4*T c * residual c l p
def dy (c l : K) (p : Pair) :=
  sw c * C (velocity c p).2 + 267 * residual c l p

theorem sw_ne (c : K) (e : Contact) : (sw c).eval (param c e) ≠ 0 := by
  rw [sw,eval_mul,W,eval_pow,param_eval]
  exact mul_ne_zero (scaleR_at c e) (w_ne K e)

theorem xy_at (c : K) (e : Contact) :
    (sx c).eval (param c e) = (sw c).eval (param c e) * (site K (pairOf e)).1 ∧
    (sy c).eval (param c e) = (sw c).eval (param c e) * (site K (pairOf e)).2 := by
  simp only [sx,sy,sw,eval_mul,W,Ux,Uy,eval_add,eval_ofNat,eval_pow,eval_one,param_eval,mul_assoc]
  exact ⟨congrArg (_ * ·) (at_site K e).1,congrArg (_ * ·) (at_site K e).2⟩

theorem dxy_at (c l : K) (e : Contact) :
    (dx c l (pairOf e)).eval (param c e) =
      (sw c).eval (param c e) * (velocity c (pairOf e)).1 ∧
    (dy c l (pairOf e)).eval (param c e) =
      (sw c).eval (param c e) * (velocity c (pairOf e)).2 := by
  simp only [dx,dy,eval_add,eval_mul,eval_C,residual_at,mul_zero,add_zero,and_self]

def alongX (c l : K) (e : Contact) := line (sx c) (dx c l (pairOf e))
def alongY (c l : K) (e : Contact) := line (sy c) (dy c l (pairOf e))
def alongF (c l : K) (e : Contact) :=
  secant (sw c) (sx c) (sy c) (dx c l (pairOf e)) (dy c l (pairOf e))

theorem through (c l r : K) (e : Contact) :
    ((alongX c l e).eval (C r)).eval (param c e) =
      (sw c).eval (param c e) * (moving c r (number e)).1 ∧
    ((alongY c l e).eval (C r)).eval (param c e) =
      (sw c).eval (param c e) * (moving c r (number e)).2 := by
  rw [alongX,alongY,eval_line,eval_line,eval_add,eval_mul,eval_C,eval_add,eval_mul,eval_C,
    (xy_at c e).1,(xy_at c e).2,(dxy_at c l e).1,(dxy_at c l e).2,moving_at]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  constructor <;> ring

theorem dxy_identity (c l : K) (p : Pair) :
    gx (T c) * dx c l p + gy (T c) * dy c l p = scaleR (T c) * rhs c l := by
  unfold dx dy sw
  have eq : gx (T c) * (4*T c) * residual c l p +
      gy (T c) * 267 * residual c l p = scaleR (T c) * residual c l p := by
    rw [← add_mul,bezout]
  unfold residual at *
  linear_combination eq

theorem along_eq (c l : K) (e : Contact) :
    curve (C (sw c)) (alongX c l e) (alongY c l e) = X * alongF c l e := by
  have h : curve (sw c) (sx c) (sy c) = 0 := by
    rw [sw,sx,sy,curve_hom,curve_eq,mul_zero]
  exact secant_eq h _ _

theorem along_zero (c l : K) (e : Contact) :
    (alongF c l e).eval 0 = scaleR (T c)^6 * (product (param c) * rhs c l) := by
  rw [alongF,secant_zero,sw,sx,sy,partialX_hom,partialY_hom,gx_factor,gy_factor]
  linear_combination scaleR (T c)^5 * product (param c) * dxy_identity c l (pairOf e)

theorem along_value (c l r : K) (e : Contact) :
    curve (sw c) ((alongX c l e).eval (C r)) ((alongY c l e).eval (C r)) =
      C r * (alongF c l e).eval (C r) := by
  have h := congrArg (eval (C r)) (along_eq c l e)
  simpa only [curve,eval_add,eval_sub,eval_mul,eval_pow,eval_ofNat,eval_C,eval_X] using h

end
end EPI.Roster.Direct
