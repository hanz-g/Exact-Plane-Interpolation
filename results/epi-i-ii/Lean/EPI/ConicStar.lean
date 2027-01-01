import EPI.ConicIncidence

/-! A star with three prescribed directions. The radial coefficients
are polynomial in the slopes, allowing one of the slopes to be zero. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar EPI.Matching
variable {r : K}

namespace Star
variable (p x y z t : K)

def radius (y z t : K) := 1-t*y*z
def point := place p (radius y z t) (radius y z t*x)
def origin := place p (0:K) 0
def s₁ (x y z : K) := x+y+z
def s₂ (x y z : K) := x*y+x*z+y*z
def s₃ (x y z : K) := x*y*z

def L : R K := C (t*s₃ x y z)*axis p-X 1
def M : R K := C (t*s₂ x y z-1)*axis p + C (t^2*s₃ x y z-t*s₁ x y z)*X 1

theorem hom_L : IsHomogeneous (L p x y z t) 1 :=
  (lin _ (axis_hom p)).sub (isHomogeneous_X _ _)

theorem hom_M : IsHomogeneous (M p x y z t) 1 :=
  (lin _ (axis_hom p)).add (lin _ (isHomogeneous_X _ _))

theorem passes_L : passes (point p x y z t) (U p) (L p x y z t) := by
  rw [passes,point,U_val,L,map_sub,map_mul,eval_C,axis_eval,y_eval]
  unfold radius s₃
  ring

theorem passes_M : passes (point p x y z t) (V p t) (M p x y z t) := by
  rw [passes,point,V_val,M,map_add,map_mul,map_mul,eval_C,eval_C,axis_eval,y_eval]
  unfold radius s₁ s₂ s₃
  ring

theorem cycle_L : L p y z x t = L p x y z t := by
  rw [L,L,show s₃ y z x = s₃ x y z by unfold s₃;ring]

theorem cycle_M : M p y z x t = M p x y z t := by
  rw [M,M,show s₁ y z x = s₁ x y z by unfold s₁;ring,
    show s₂ y z x = s₂ x y z by unfold s₂;ring,show s₃ y z x = s₃ x y z by unfold s₃;ring]

theorem first : Pencil (origin p) (point p x y z t) (point p y z x t) (point p z x y t)
    (U p) (L p x y z t) := by
  apply pencil (hom_U p) (hom_L p x y z t)
  · rw [passes,origin,U_val,L,map_sub,map_mul,eval_C,axis_eval,y_eval]
    ring
  · exact passes_L _ _ _ _ _
  · rw [← cycle_L];exact passes_L _ _ _ _ _
  · rw [← cycle_L,← cycle_L p y z x];exact passes_L _ _ _ _ _

theorem second : Pencil (origin p) (point p x y z t) (point p y z x t) (point p z x y t)
    (V p t) (M p x y z t) := by
  apply pencil (hom_V p t) (hom_M p x y z t)
  · rw [passes,origin,V_val,M,map_add,map_mul,map_mul,eval_C,eval_C,axis_eval,y_eval]
    ring
  · exact passes_M _ _ _ _ _
  · rw [← cycle_M];exact passes_M _ _ _ _ _
  · rw [← cycle_M,← cycle_M p y z x];exact passes_M _ _ _ _ _

end Star

end
end EPI.Quartet.Conic
