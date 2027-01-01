import EPI.ConicStar

/-! A triangle realizing three given finite directions. This scaling
makes the linear part of the conic for X² have Y coefficient one.
No inverse of a prescribed slope occurs. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar EPI.Matching
variable {r : K}

namespace Triangle
variable (p x y z t : K)

def vertex (p s a : K) := place p s (s*a)

def origin (p : K) := place p 0 0
def B := vertex p (y-z) x
def D := vertex p (x-z) y

def P : R K := C (z-x-y)*axis p+X 1
def L : R K := C z*X 1-C (x*y)*axis p
def W : R K := C (z*(x+y)-x*y)*X 1-C (x*y*z)*axis p

theorem hom_P : IsHomogeneous (P p x y z) 1 :=
  (lin _ (axis_hom p)).add (isHomogeneous_X _ _)

theorem hom_L : IsHomogeneous (L p x y z) 1 :=
  (lin _ (isHomogeneous_X _ _)).sub (lin _ (axis_hom p))

theorem hom_W : IsHomogeneous (W p x y z) 1 :=
  (lin _ (isHomogeneous_X _ _)).sub (lin _ (axis_hom p))

theorem P_eval (u v : K) :
    eval (markCoordinate (place p u v)) (P p x y z) = (z-x-y)*u+v := by
  rw [P,map_add,map_mul,eval_C,axis_eval,y_eval]

theorem L_eval (u v : K) :
    eval (markCoordinate (place p u v)) (L p x y z) = z*v-x*y*u := by
  rw [L,map_sub,map_mul,map_mul,eval_C,eval_C,axis_eval,y_eval]

theorem W_eval (u v : K) :
    eval (markCoordinate (place p u v)) (W p x y z) = (z*(x+y)-x*y)*v-x*y*z*u := by
  rw [W,map_sub,map_mul,map_mul,eval_C,eval_C,axis_eval,y_eval]

def Through (f g : R K) : Prop :=
  passes (origin p) f g ∧ passes (B p x y z) f g ∧ passes (D p x y z) f g

theorem P_through : Through p x y z (axis p^2) (P p x y z) := by
  unfold Through passes origin B D vertex
  simp only [map_pow,axis_eval,P_eval]
  constructor
  · ring
  constructor <;> ring

theorem L_through : Through p x y z (U p) (L p x y z) := by
  unfold Through passes origin B D vertex
  simp only [U_val,L_eval]
  constructor
  · ring
  constructor <;> ring

theorem W_through : Through p x y z (X 1^2) (W p x y z) := by
  unfold Through passes origin B D vertex
  simp only [map_pow,y_eval,W_eval]
  constructor
  · ring
  constructor <;> ring

end Triangle

end
end EPI.Quartet.Conic
