import EPI.ConicRestriction

/-! Restriction to an active edge agrees with a regular vector-valued
family. This assertion is uniform in the choice of the polynomial lift. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open Polynomial Module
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

variable {u v : K → K × K}

theorem determined (ha : Along s x a b) (hi : intercept s x a = h)
    (l : f.totalDegree ≤ m+n) (p : f ∈ markedIdeal a^m) (q : f ∈ markedIdeal b^n) :
    trace s x h f = pair (xcoord s a) (xcoord s b) m n *
      C ((trace s x h (top (m+n) f)).coeff (m+n)) := by
  rw [← top_eq s x h l]
  apply saturate (bound _ _ l)
  have nz : xcoord s a - xcoord s b ≠ 0 := by
    rw [← neg_sub,neg_ne_zero]
    exact ha.nonzero
  have e := isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr nz)
  exact e.pow.mul_dvd (trace_order (start s h) (finish s x h) _ (by rw [endpoint hi];exact p))
    (trace_order (start s h) (finish s x h) _ (by rw [endpoint ((intercept_other ha).trans hi)];exact q))

def data (s x h : K) (u v : K → K × K) (m n : ℕ) (f : R K) (t : K) :=
  pair (xcoord s (u t)) (xcoord s (v t)) m n * C ((trace s x h f).coeff (m+n))

theorem regular (r : Trace s x h u v) (m n : ℕ) (g : R K) :
    Family (data s x h u v m n g) := by
  have a : Family fun t => X-C (xcoord s (u t)) :=
    (Family.fixed X).sub (Family.alg (A:=K[X]) r.left)
  have b : Family fun t => X-C (xcoord s (v t)) :=
    (Family.fixed X).sub (Family.alg (A:=K[X]) r.right)
  exact ((a.pow m).mul (b.pow n)).mul (Family.fixed _)

theorem impose (r : Trace s x h u v) (m n : ℕ) :
    ∀ᶠ t in cofinite, ∀ f : R K, f.totalDegree ≤ m+n →
      f ∈ markedIdeal (u t)^m → f ∈ markedIdeal (v t)^n →
      trace s x h f = data s x h u v m n (top (m+n) f) t := by
  filter_upwards [r.along,r.intercept_eq] with t a e
  exact fun _ => determined a e

end Trace

end
end EPI.Quartet.Conic
