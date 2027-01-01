import EPI.ConicMotion
import EPI.QuartetActual

/-! A local model bundles the common residual lift with three fixed
affine edges. Only endpoints incident with those edges must be regular. -/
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

structure Trace (s x h : K) (a b : K → K × K) : Prop where
  along : ∀ᶠ t in cofinite, Along s x (a t) (b t)
  intercept_eq : ∀ᶠ t in cofinite, intercept s x (a t) = h
  left : Regular fun t => xcoord s (a t)
  right : Regular fun t => xcoord s (b t)

def count (o : Cluster K) := o.v.core.b-1

structure Model (o : Cluster K) (s : K) where
  e : ℕ
  x : K
  y : K
  z : K
  h : K
  seed : Seed K e
  X_eq : seed.X = axis s
  Y_eq : seed.Y = X 1
  phi_eq : seed.phi = Star.cubic s x y z
  odd : o.v.core.even = false
  deg : degree e (count o) = o.v.core.h
  first : count o+1+e = o.v.core.first
  side : count o+1 = o.v.core.b
  last : count o+e = o.v.core.last
  orig : Directions o.v s x y z o.a o.b o.c o.d
  regular : ∀ᶠ t in cofinite, General (seed.a t) (seed.b t) (seed.c t) (seed.d t)
  ab : Trace s x 0 seed.a seed.b
  ac : Trace s y 0 seed.a seed.c
  third : Trace s z h (fun t => thirdA o.v (seed.a t) (seed.b t))
    (fun t => thirdB o.v (seed.c t) (seed.d t))

namespace Model
variable (w : Model o s)

theorem along : ∀ᶠ t in cofinite, Directions o.v s w.x w.y w.z
    (w.seed.a t) (w.seed.b t) (w.seed.c t) (w.seed.d t) := by
  filter_upwards [w.ab.along,w.ac.along,w.third.along] with t a b c
  refine ⟨a,b,?_⟩
  unfold thirdA thirdB at c
  split <;> simp_all only [Bool.false_eq_true,↓reduceIte]

def motion (t : K) : Cluster.Motion o := by
  classical
  exact if h : Directions o.v s w.x w.y w.z
      (w.seed.a t) (w.seed.b t) (w.seed.c t) (w.seed.d t) ∧
      General (w.seed.a t) (w.seed.b t) (w.seed.c t) (w.seed.d t)
    then Directions.motion w.orig h.1 w.odd h.2 else Cluster.Motion.stay o

theorem points :
    ∀ᶠ t in cofinite, (w.motion t).points =
      sites (w.seed.a t) (w.seed.b t) (w.seed.c t) (w.seed.d t) := by
  filter_upwards [w.along.and w.regular] with t h
  simp only [motion,dite_eq_left h]
  rfl

end Model

end
end EPI.Quartet.Conic
