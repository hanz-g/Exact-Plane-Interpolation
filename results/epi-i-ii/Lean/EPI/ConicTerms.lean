import EPI.Penultimate
import EPI.QuartetMarks

/-! Two adjacent homogeneous terms. Index k represents a polynomial
of degree at most k+1, permitting degree drops in linear combinations. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


variable {k l : ℕ}

structure Terms (k : ℕ) (f p u : R K) : Prop where
  bound : f.totalDegree ≤ k+1
  leading : top (k+1) f = p
  next : top k f = u

theorem Terms.add (h : Terms k f p u) (t : Terms k g q v) :
    Terms k (f+g) (p+q) (u+v) :=
  ⟨(totalDegree_add ..).trans (max_le h.bound t.bound),
    by rw [map_add,h.leading,t.leading],by rw [map_add,h.next,t.next]⟩

theorem Terms.sub (h : Terms k f p u) (t : Terms k g q v) :
    Terms k (f-g) (p-q) (u-v) :=
  ⟨(totalDegree_sub ..).trans (max_le h.bound t.bound),
    by rw [map_sub,h.leading,t.leading],by rw [map_sub,h.next,t.next]⟩

theorem Terms.smul (h : Terms k f p u) (r : K) :
    Terms k (r • f) (r • p) (r • u) :=
  ⟨(totalDegree_smul_le ..).trans h.bound,
    by rw [map_smul,h.leading],by rw [map_smul,h.next]⟩

theorem Terms.mul (h : Terms k f p u) (t : Terms l g q v) :
    Terms (k+l+1) (f*g) (p*q) (p*v+u*q) := by
  refine ⟨(totalDegree_mul ..).trans ((Nat.add_le_add h.bound t.bound).trans (by omega)),?_,?_⟩
  · rw [show k+l+1+1 = k+1+(l+1) by omega,top_mul h.bound t.bound,h.leading,t.leading]
  · rw [penultimate h.bound t.bound,h.leading,t.leading,h.next,t.next]

end
end EPI.Quartet.Conic
