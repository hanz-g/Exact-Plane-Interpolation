import EPI.BranchProductFormula

/-! The actual homogeneous sextic on the fivefold sample. Its two
partials restrict to the branch product times explicit low-degree factors. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
variable {S : Type*} [CommRing S]

def W (t : S) := t^2
def Ux (t : S) := t^6 + t
def Uy (t : S) := 89*t^5 + 1

def curve (w x y : S) :=
  x^2*y^4 - 62742241*w*x^5 + 64825464*w^2*x^3*y - 2083136*w^3*x*y^2 -
    w*y^5 - 5277319168*w^6

def partialX (w x y : S) :=
  2*x*y^4 - 5*62742241*w*x^4 + 3*64825464*w^2*x^2*y - 2083136*w^3*y^2

def partialY (w x y : S) :=
  4*x^2*y^3 + 64825464*w^2*x^3 - 2*2083136*w^3*x*y - 5*w*y^4

def gx (t : S) := -(704969*t*(267*t^5-2))
def gy (t : S) := 704969*t^2*(4*t^5-1)
def scaleR (t : S) := -(259*704969*t^2)

theorem curve_eq (t : S) : curve (W t) (Ux t) (Uy t) = 0 := by
  unfold curve W Ux Uy
  ring

theorem curve_hom (r w x y : S) : curve (r*w) (r*x) (r*y) = r^6 * curve w x y := by
  unfold curve
  ring

theorem partialX_hom (r w x y : S) :
    partialX (r*w) (r*x) (r*y) = r^5 * partialX w x y := by
  unfold partialX
  ring

theorem partialY_hom (r w x y : S) :
    partialY (r*w) (r*x) (r*y) = r^5 * partialY w x y := by
  unfold partialY
  ring

theorem gx_formula (t : S) :
    partialX (W t) (Ux t) (Uy t) = H (t^5) * (-(t*(267*t^5-2))) := by
  unfold partialX W Ux Uy H branchForm
  ring

theorem gy_formula (t : S) :
    partialY (W t) (Ux t) (Uy t) = H (t^5) * (t^2*(4*t^5-1)) := by
  unfold partialY W Ux Uy H branchForm
  ring

theorem bezout (t : S) : gx t * (4*t) + gy t * 267 = scaleR t := by
  unfold gx gy scaleR
  ring

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem gx_factor (c : K) :
    partialX (W (T c)) (Ux (T c)) (Uy (T c)) = product (param c) * gx (T c) := by
  rw [gx_formula,formula]
  unfold gx
  ring

theorem gy_factor (c : K) :
    partialY (W (T c)) (Ux (T c)) (Uy (T c)) = product (param c) * gy (T c) := by
  rw [gy_formula,formula]
  unfold gy
  ring

theorem scaleR_ne (e : Contact) : scaleR (coords K e) ≠ 0 := by
  exact neg_ne_zero.mpr (mul_ne_zero (by norm_num)
    (pow_ne_zero 2 ((coords_regular K).nonzero e)))

theorem scaleR_at (c : K) (e : Contact) :
    (scaleR (T c)).eval (param c e) ≠ 0 := by
  simpa only [scaleR,eval_neg,eval_mul,eval_pow,eval_ofNat,param_eval] using
    (scaleR_ne (K := K) e)

end
end EPI.Roster.Direct
