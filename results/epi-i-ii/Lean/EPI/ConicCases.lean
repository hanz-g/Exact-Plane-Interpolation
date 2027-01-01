import EPI.ConicModel

/-! Build a model at every sufficiently general free direction of any
odd quartet. Only the residual order determines the initial data. -/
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

variable {v : Diagram}

variable {o : Cluster K} {e : ℕ}

theorem Trace.ray (s x : K) {a : K → K} (h : Regular a) (g : a 0 ≠ 0) :
    Trace s x 0 (fun _ => place s 0 0) (fun t => place s (a t) (a t*x)) := by
  refine ⟨(h.nonzero g).mono (fun _ k => along_ray k),
    Eventually.of_forall (fun _ => ?_),regular_const _,?_⟩
  · simp [intercept,xcoord,place]
  · simp only [xcoord,place,add_sub_cancel_right]
    exact h

theorem Trace.fixed (r : Along s x a b) :
    Trace s x (intercept s x a) (fun _ : K => a) (fun _ => b) :=
  ⟨Eventually.of_forall fun _ => r,Eventually.of_forall fun _ => rfl,
    regular_const _,regular_const _⟩

theorem Star.traced (s x y z : K) :
    Trace s x 0 (fun _ => Star.origin s) (Star.point s x y z) :=
  Trace.ray s x (Star.radius_regular y z) (by simp [Star.radius])

theorem model_star (r : Directions o.v s x y z o.a o.b o.c o.d)
    (h : o.v.core = Core.oddStar m) (l : 4 ≤ o.v.core.h) : Nonempty (Model o s) := by
  obtain ⟨a,b,c⟩ := r.distinct o.general
  have f : o.v.core.star = true := by rw [h];rfl
  rw [h,Core.h] at l
  refine ⟨⟨1,x,y,z,0,Star.seed s x y z,rfl,rfl,rfl,by rw [h];rfl,?_,?_,?_,?_,r,
    Star.general _ _ _ _ a b c,Star.traced _ _ _ _,Star.traced _ _ _ _,?_⟩⟩
  · simp [count,h,degree,Core.b,Core.h];omega
  · simp [count,h,Core.b,Core.first];omega
  · simp [count,h,Core.b];omega
  · simp [count,h,Core.last,Core.b];omega
  · simp only [thirdA,thirdB,f,↓reduceIte]
    exact Star.traced s z x y

theorem model_triangle (r : Directions o.v s x y z o.a o.b o.c o.d)
    (h : o.v.core = Core.oddTriangle m) : Nonempty (Model o s) := by
  obtain ⟨a,b,c⟩ := r.distinct o.general
  have f : o.v.core.star = false := by rw [h];rfl
  have u := (triangle_directions f s a b c 0).third
  rw [f,ite_eq_right (by decide : ¬false = true)] at u
  refine ⟨⟨0,x,y,z,intercept s z (Triangle.B s x y z),Triangle.seed s x y z,rfl,rfl,rfl,
    by rw [h];rfl,?_,?_,?_,?_,r,Triangle.general _ _ _ _ a b c,?_,?_,?_⟩⟩
  · simp [count,h,degree,Core.h,Core.b];omega
  · simp [count,h,Core.first,Core.b]
  · simp [count,h,Core.b]
  · simp [count,h,Core.last,Core.b]
  · exact Trace.ray s x (regular_const (y-z)) (sub_ne_zero.mpr c)
  · exact Trace.ray s y (regular_const (x-z)) (sub_ne_zero.mpr b)
  · simp only [thirdA,thirdB,f,Bool.false_eq_true,↓reduceIte]
    exact Trace.fixed u

theorem models (o : Cluster K) (h : o.v.core.even = false) (l : 4 ≤ o.v.core.h) :
    ∀ᶠ s in cofinite, Nonempty (Model o s) := by
  filter_upwards [directions o.v o.general] with s hs
  obtain ⟨x,y,z,r⟩ := hs
  cases e : o.v.core with
  | oddStar m => exact model_star r e l
  | oddTriangle m => exact model_triangle r e
  | _ => simp [e,Core.even] at h

end
end EPI.Quartet.Conic
