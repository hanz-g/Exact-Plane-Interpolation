import EPI.ConicDirections

/-! Normalize each active equation by its nonzero X displacement.
The remaining line has fixed homogeneous part and a single intercept. -/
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

def intercept (s x : K) (a : K × K) := a.2-x*xcoord s a
def fixedEdge (s x h : K) : R K := Star.line s x - C h

theorem line_hom (s x : K) : IsHomogeneous (Star.line s x) 1 :=
  (isHomogeneous_X _ _).sub (lin x (axis_hom s))

theorem edge_terms (s x h : K) :
    Terms 0 (fixedEdge s x h) (Star.line s x) (-C h) :=
  by simpa only [fixedEdge,sub_eq_add_neg] using terms_hom (line_hom s x) (isHomogeneous_C _ h).neg

theorem Along.diff (h : Along s x a b) : b.1-a.1 = width s a b * (1+s*x) := by
  have e := h.equation
  unfold width xcoord at e ⊢
  linear_combination s*e

theorem Along.eqn (h : Along s x a b) :
    PlaneLine.eqn a b = C (width s a b) * fixedEdge s x (intercept s x a) := by
  rw [PlaneLine.eqn,h.diff,h.equation]
  simp only [fixedEdge,Star.line,axis,intercept,xcoord,map_mul,map_add,map_sub,map_one]
  ring

theorem Along.top (h : Along s x a b) :
    Leading.top 1 (PlaneLine.eqn a b) = C (width s a b) * Star.line s x := by
  rw [h.eqn,← smul_eq_C_mul,map_smul,(edge_terms s x (intercept s x a)).leading,smul_eq_C_mul]

theorem Along.hit_left (h : Along s x a b) :
    fixedEdge s x (intercept s x a) ∈ markedIdeal a := by
  have g := PlaneLine.eqn_mem a b
  rw [h.eqn] at g
  rw [← pow_one (markedIdeal _)] at g ⊢
  exact drop_constant h.nonzero g

theorem Along.hit_right (h : Along s x a b) :
    fixedEdge s x (intercept s x a) ∈ markedIdeal b := by
  have g := PlaneLine.eqn_mem_right a b
  rw [h.eqn] at g
  rw [← pow_one (markedIdeal _)] at g ⊢
  exact drop_constant h.nonzero g

end
end EPI.Quartet.Conic
