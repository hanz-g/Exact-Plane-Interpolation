import EPI.ConicTerms

/-! Prescribe the two leading terms in the residual four-point ideals.
Use e=1 for a star and e=0 for a triangle. The parameter m is b−1. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


def height (e m : ℕ) := e+1+m*2

def Lift (a b c d : K × K) (e m : ℕ) (p u : R K) : Prop :=
  ∃ f, Marks a b c d (m+1+e) (m+1) (m+1) (m+e) f ∧ Terms (height e m) f p u

def Pencil (a b c d : K × K) (p u : R K) : Prop :=
  ∃ f, Fits a b c d 1 f ∧ Terms 1 f p u

variable {e : ℕ}

theorem Lift.add (h : Lift a b c d e m p u) (t : Lift a b c d e m q v) :
    Lift a b c d e m (p+q) (u+v) := by
  obtain ⟨f,r,y⟩ := h
  obtain ⟨g,s,z⟩ := t
  exact ⟨f+g,⟨add_mem r.one s.one,add_mem r.two s.two,add_mem r.three s.three,
    add_mem r.four s.four⟩,y.add z⟩

theorem Lift.sub (h : Lift a b c d e m p u) (t : Lift a b c d e m q v) :
    Lift a b c d e m (p-q) (u-v) := by
  obtain ⟨f,r,y⟩ := h
  obtain ⟨g,s,z⟩ := t
  exact ⟨f-g,⟨sub_mem r.one s.one,sub_mem r.two s.two,sub_mem r.three s.three,
    sub_mem r.four s.four⟩,y.sub z⟩

theorem Lift.smul (h : Lift a b c d e m p u) (w : K) :
    Lift a b c d e m (w • p) (w • u) := by
  obtain ⟨f,r,y⟩ := h
  refine ⟨w • f,?_,y.smul w⟩
  rw [smul_eq_C_mul]
  exact ⟨Ideal.mul_mem_left _ _ r.one,Ideal.mul_mem_left _ _ r.two,
    Ideal.mul_mem_left _ _ r.three,Ideal.mul_mem_left _ _ r.four⟩

theorem Lift.extend (h : Lift a b c d e m q v) (t : Pencil a b c d p u) :
    Lift a b c d e (m+1) (p*q) (p*v+u*q) := by
  obtain ⟨f,r,y⟩ := t
  obtain ⟨g,s,z⟩ := h
  refine ⟨f*g,?_,?_⟩
  · have more {x : K × K} {i j : ℕ} (e : i=1+j)
        (a : f ∈ markedIdeal x^1) (b : g ∈ markedIdeal x^j) : f*g ∈ markedIdeal x^i := by
      rw [e,pow_add]
      exact Ideal.mul_mem_mul a b
    exact ⟨more (by omega) r.one s.one,more (by omega) r.two s.two,
      more (by omega) r.three s.three,more (by omega) r.four s.four⟩
  · rw [show height e (m+1) = 1+height e m+1 by unfold height;omega]
    exact y.mul z

end
end EPI.Quartet.Conic
