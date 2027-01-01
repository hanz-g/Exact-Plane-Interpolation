import EPI.ConicAttach

/-! Attach a fixed factor of possibly zero degree and record its
contribution to the penultimate term independently of the chosen lift. -/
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

def lower (m : ℕ) (f : R K) : R K := if m = 0 then 0 else top (m-1) f

theorem multiply {k : ℕ} (h : f.totalDegree ≤ m) (t : Terms k g p u) :
    Terms (m+k) (f*g) (top m f*p) (top m f*u + lower m f*p) := by
  cases m with
  | zero =>
    have e := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    rw [e]
    simp only [lower,↓reduceIte,zero_mul,add_zero,Nat.zero_add,top,
      homogeneousComponent_eq_self (isHomogeneous_C _ _)]
    rw [← smul_eq_C_mul,← smul_eq_C_mul,← smul_eq_C_mul]
    exact t.smul _
  | succ m =>
    have r : Terms m f (top (m+1) f) (lower (m+1) f) :=
      ⟨h,rfl,by simp [lower]⟩
    rw [show m+1+k = m+k+1 by omega]
    exact r.mul t

namespace Model
variable (w : Model o s)

theorem heights : o.v.fixedDegree 0 + height w.e (count o) + 1 = o.v.l := by
  have e := height_eq w.e (count o)
  have d := w.deg
  unfold Diagram.l Diagram.fixedDegree
  omega

theorem lifted (f : R K) (h : Terms (height w.e (count o)) f p u) :
    Terms (o.v.l-1) (w.divisor 0*f) (o.fixed*p) (o.fixed*u + lower (o.v.fixedDegree 0)
      (w.divisor 0)*p) := by
  have a := multiply (w.bound 0) h
  rw [w.leading,show o.v.fixedDegree 0 + height w.e (count o) = o.v.l-1
      by have := w.heights;omega] at a
  exact a

end Model

end
end EPI.Quartet.Conic
