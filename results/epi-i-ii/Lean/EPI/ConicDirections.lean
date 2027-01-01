import EPI.ConicSlope

/-! Existence and distinctness of all three finite slopes are derived
from the actual active affine edges. The set of allowed axes is cofinite. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar EPI.Matching
variable {r : K}

variable {x y z : K}

variable {s : K} {j : ℕ}

structure Directions (v : Diagram) (s x y z : K) (a b c d : K × K) : Prop where
  first : Along s x a b
  second : Along s y a c
  third : if v.core.star then Along s z a d else Along s z b c

variable {v : Diagram}

theorem Directions.distinct (h : Directions v s x y z a b c d) (l : General a b c d) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨h.first.different h.second l.abc,?_⟩
  have b := h.third
  split at b
  · exact ⟨h.first.different b l.abd,h.second.different b l.ac.back.abc⟩
  · exact ⟨h.first.reverse.different b (reverse l.abc),
      h.second.reverse.different b.reverse (rotate (rotate l.abc))⟩

theorem directions (v : Diagram) (h : General a b c d) :
    ∀ᶠ p in cofinite, ∃ x y z, Directions v p x y z a b c d := by
  filter_upwards [take_slope (neq h.abc),take_slope (neq h.ac.abc),
    take_slope (neq h.ad.abc),take_slope (neq h.bc.abc)] with t u w k l
  by_cases r : v.core.star = true
  · exact ⟨_,_,_,u,w,by rw [ite_eq_left r];exact k⟩
  · exact ⟨_,_,_,u,w,by rw [ite_eq_right r];exact l⟩

theorem along_ray {k : K} (h : k ≠ 0) :
    Along s x (place s 0 0) (place s k (k*x)) := by
  constructor <;> simp [width,place,xcoord,h]

theorem star_directions (e : v.core.star = true) (s x y z : K) :
    ∀ᶠ t in cofinite, Directions v s x y z (Star.origin s) (Star.point s x y z t)
      (Star.point s y z x t) (Star.point s z x y t) := by
  have a (u v : K) := (Star.radius_regular u v).nonzero (by simp [Star.radius])
  filter_upwards [a y z,a z x,a x y] with t b c d
  exact ⟨along_ray b,along_ray c,by rw [ite_eq_left e];exact along_ray d⟩

theorem triangle_directions (e : v.core.star = false) (s : K)
    (h : x ≠ y) (k : x ≠ z) (l : y ≠ z) (t : K) :
    Directions v s x y z (Triangle.origin s) (Triangle.B s x y z) (Triangle.D s x y z)
      (Triangle.point s x y z t) := by
  refine ⟨along_ray (sub_ne_zero.mpr l),along_ray (sub_ne_zero.mpr k),?_⟩
  rw [e,ite_eq_right (by decide : ¬false = true)]
  constructor
  · simpa [width,Triangle.B,Triangle.D,Triangle.vertex,place,xcoord,sub_eq_zero] using h
  · simp only [width,Triangle.B,Triangle.D,Triangle.vertex,place,xcoord]
    ring

end
end EPI.Quartet.Conic
