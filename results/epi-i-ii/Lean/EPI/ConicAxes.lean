import EPI.ConicPoles
import EPI.MatchExpansion

/-! The affine coordinates (X−pY,Y) in which the moving direction is
at infinity. Include the axes and both leading conics as actual forms. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar EPI.Matching
variable {r : K}

def place (p x y : K) : K × K := (x+p*y,y)
def xcoord (p : K) (a : K × K) := a.1-p*a.2

theorem place_coord (p : K) (a : K × K) : place p (xcoord p a) a.2 = a := by
  simp [place,xcoord]

theorem axis_eval (p x y : K) :
    eval (markCoordinate (place p x y)) (axis p) = x := by
  rw [axis,map_sub,map_mul,eval_X,eval_C,eval_X]
  exact add_sub_cancel_right x (p*y)

theorem y_eval (p x y : K) :
    eval (markCoordinate (place p x y)) (X 1) = y := by
  rw [eval_X];rfl

theorem axis_area (p x y u v s t : K) :
    area (place p x y) (place p u v) (place p s t) =
      (u-x)*(t-y)-(v-y)*(s-x) := by
  simp only [area,place]
  ring

theorem terms_hom {n : ℕ} (h : IsHomogeneous f (n+1)) (k : IsHomogeneous g n) :
    Terms n (f+g) f g := by
  refine ⟨(totalDegree_add ..).trans (max_le h.totalDegree_le
    (k.totalDegree_le.trans (Nat.le_succ _))),?_,?_⟩
  · rw [map_add,top,homogeneousComponent_eq_self h,
      homogeneousComponent_eq_zero _ _ (Nat.lt_succ_of_le k.totalDegree_le),add_zero]
  · rw [map_add,top,homogeneousComponent_eq_self k,
      homogeneousComponent_of_mem (show f ∈ forms K (n+1) from h),
      ite_eq_right (by omega),zero_add]

theorem linear_terms (h : IsHomogeneous f 1) : Terms 0 f f 0 := by
  simpa using terms_hom h (isHomogeneous_zero _ _ 0)

theorem lin {n : ℕ} (c : K) (h : IsHomogeneous f n) : IsHomogeneous (C c*f) n := by
  rw [← smul_eq_C_mul]
  exact (forms K n).smul_mem c h

def U (p : K) := axis p * X 1
def V (p d : K) := (axis p)^2 + C d * (X 1)^2

theorem hom_U (p : K) : IsHomogeneous (U p) 2 :=
  (axis_hom p).mul (isHomogeneous_X _ _)

theorem hom_V (p t : K) : IsHomogeneous (V p t) 2 :=
  ((axis_hom p).pow 2).add (lin t ((isHomogeneous_X K 1).pow 2))

theorem U_val (p x y : K) :
    eval (markCoordinate (place p x y)) (U p) = x*y := by
  rw [U,map_mul,axis_eval,y_eval]

theorem V_val (p d x y : K) :
    eval (markCoordinate (place p x y)) (V p d) = x^2 + d*y^2 := by
  rw [V,map_add,map_mul,map_pow,map_pow,axis_eval,y_eval,eval_C]

end
end EPI.Quartet.Conic
