import EPI.ConicStar

/-! A polynomial Vandermonde determinant proves noncollinearity for
all but finitely many parameters, including the horizontal-edge chart. -/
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

theorem radius_regular : Regular (radius y z) := by
  change Regular (fun t => 1-t*y*z)
  simpa only [sub_eq_add_neg] using (regular_const (1:K)).add
    ((((param K).mul (regular_const y)).mul (regular_const z)).neg)

theorem area_first : area (origin p) (point p x y z t) (point p y z x t) =
    radius y z t * radius z x t * (y-x) := by
  rw [origin,point,point,axis_area]
  ring

theorem area_second : area (origin p) (point p x y z t) (point p z x y t) =
    radius y z t * radius x y t * (z-x) := by
  rw [origin,point,point,axis_area]
  ring

theorem area_remaining :
    area (point p x y z t) (point p y z x t) (point p z x y t) =
      t*(y-x)*(z-x)*(z-y) := by
  rw [point,point,point,axis_area]
  unfold radius
  ring

theorem general (h : x ≠ y) (k : x ≠ z) (l : y ≠ z) :
    ∀ᶠ t in cofinite, General (origin p) (point p x y z t) (point p y z x t)
      (point p z x y t) := by
  have a (u v : K) := (radius_regular u v).nonzero (by simp [radius])
  have nt : ∀ᶠ t : K in cofinite, t ≠ 0 := (Set.finite_singleton 0).compl_mem_cofinite
  filter_upwards [a x y,a y z,a z x,nt] with t xy yz zx nz
  have hx := sub_ne_zero.mpr h.symm
  have hy := sub_ne_zero.mpr k.symm
  have hz := sub_ne_zero.mpr l.symm
  constructor
  · rw [area_first]
    exact mul_ne_zero (mul_ne_zero yz zx) hx
  · rw [area_second]
    exact mul_ne_zero (mul_ne_zero yz xy) hy
  · rw [← cycle,area_first]
    exact mul_ne_zero (mul_ne_zero zx xy) hz
  · rw [← cycle,area_remaining]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero nz hx) hy) hz

end Star

end
end EPI.Quartet.Conic
