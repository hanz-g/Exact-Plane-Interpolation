import EPI.ConicCritical

/-! Parametrize the three fixed affine edges. Each moving endpoint
has a regular parameter even when the fourth point escapes. -/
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

variable {h k : K} {n : ℕ}
namespace Trace

def start (s h : K) := place s 0 h
def finish (s x h : K) := place s 1 (h+x)
def trace (s x h : K) := restrict (start s h) (finish s x h)

theorem start_width (s x h : K) : width s (start s h) (finish s x h) = 1 := by
  simp [start,finish,place,width,xcoord]

theorem pair_ne (s x h : K) : start s h ≠ finish s x h := by
  intro e
  have k := start_width s x h
  rw [e,width,sub_self] at k
  exact zero_ne_one k

theorem equation (s x h : K) : eqn (start s h) (finish s x h) = fixedEdge s x h := by
  have k : Along s x (start s h) (finish s x h) := by
    constructor <;> rw [start_width] <;> simp [start,finish,place]
  rw [k.eqn,start_width,map_one,one_mul,show intercept s x (start s h) = h by
    simp [start,intercept,place,xcoord]]

theorem divides (e : trace s x h f = 0) : fixedEdge s x h ∣ f := by
  rw [← equation]
  exact factor (pair_ne _ _ _) f e

theorem param_at (s x h t : K) :
    atTime (start s h) (finish s x h) t = place s t (h+t*x) := by
  simp only [atTime,start,finish,place,Prod.mk.injEq]
  constructor <;> ring

theorem endpoint (l : intercept s x a = h) :
    atTime (start s h) (finish s x h) (xcoord s a) = a := by
  rw [param_at,← l,intercept,show a.2-x*xcoord s a+xcoord s a*x = a.2 by ring,place_coord]

theorem intercept_other (l : Along s x a b) : intercept s x b = intercept s x a := by
  have q := l.equation
  unfold width at q
  unfold intercept
  linear_combination q

theorem trace_of_edge (s x h y k t : K) :
    (trace s x h (fixedEdge s y k)).eval t = h+t*x-y*t-k := by
  rw [trace,value,param_at,fixedEdge,Star.line,map_sub,map_sub,map_mul,eval_C,eval_C,
    axis_eval,y_eval]

theorem distinct (hxy : x ≠ y) (s h k : K) : trace s x h (fixedEdge s y k) ≠ 0 := by
  intro g
  have u := trace_of_edge s x h y k 0
  have v := trace_of_edge s x h y k 1
  rw [g,Polynomial.eval_zero] at u v
  apply hxy
  linear_combination u-v

end Trace

end
end EPI.Quartet.Conic
