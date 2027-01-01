import EPI.ConicTrianglePencil

/-! The triangle is fixed. Multiplying the area with its escaping
fourth point by t gives a regular function with nonzero constant term. -/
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

theorem avoid (a b c d : K) (h : a ≠ c) :
    ∀ᶠ t in cofinite, area (place p a b) (place p c d) (point p x y z t) ≠ 0 := by
  let f := fun t => (c-a)*(1-t*b) - (d-b)*(t*(pathX x y z t-a))
  have g : Regular f :=
    ((regular_const (c-a)).mul ((regular_const 1).sub
      ((param K).mul (regular_const b)))).sub
      ((regular_const (d-b)).mul ((param K).mul ((path_regular x y z).sub (regular_const a))))
  have n : f 0 ≠ 0 := by simpa [f] using sub_ne_zero.mpr h.symm
  have nt : ∀ᶠ t : K in cofinite, t ≠ 0 := (Set.finite_singleton 0).compl_mem_cofinite
  filter_upwards [nt,g.nonzero n] with t ht hn
  rw [point,axis_area]
  intro k
  apply hn
  unfold f
  linear_combination t*k - (c-a)*mul_inv_cancel₀ ht

theorem area_fixed : area (origin p) (B p x y z) (D p x y z) =
    (y-z)*(x-z)*(y-x) := by
  unfold origin B D vertex
  rw [axis_area]
  ring

theorem general (h : x ≠ y) (k : x ≠ z) (l : y ≠ z) :
    ∀ᶠ t in cofinite, General (origin p) (B p x y z) (D p x y z) (point p x y z t) := by
  have a := avoid p x y z 0 0 (y-z) ((y-z)*x) (sub_ne_zero.mpr l).symm
  have b := avoid p x y z 0 0 (x-z) ((x-z)*y) (sub_ne_zero.mpr k).symm
  have c := avoid p x y z (y-z) ((y-z)*x) (x-z) ((x-z)*y)
    (fun e => h (sub_left_inj.mp e.symm))
  filter_upwards [a,b,c] with t u v w
  constructor
  · rw [area_fixed]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr l) (sub_ne_zero.mpr k))
      (sub_ne_zero.mpr h.symm)
  · exact u
  · exact rotate v
  · exact rotate w

end Triangle

end
end EPI.Quartet.Conic
