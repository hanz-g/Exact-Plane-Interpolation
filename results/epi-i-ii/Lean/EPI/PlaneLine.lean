import EPI.CubicResidual

/-! Affine line through two arbitrary marks. The equation, its restriction
parameter, and the orders below are in the original polynomial plane. -/
namespace EPI.PlaneLine
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter BiranII
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {p q r : K × K}

def area (p q r : K × K) :=
  (q.1-p.1)*(r.2-p.2) - (q.2-p.2)*(r.1-p.1)

@[simp] theorem left (p q : K × K) : area p q p = 0 := by simp [area]
@[simp] theorem right (p q : K × K) : area p q q = 0 := by unfold area;ring
@[simp] theorem same (p q : K × K) : area p p q = 0 := by simp [area]

theorem cycle (p q r : K × K) : area p q r = area q r p := by unfold area;ring
theorem exchange (p q r : K × K) : area p q r = -area q p r := by unfold area;ring

open MvPolynomial

def eqn (p q : K × K) : R K :=
  C (q.1-p.1) * (X 1-C p.2) - C (q.2-p.2) * (X 0-C p.1)

theorem eval_eqn (p q r : K × K) :
    eval (markCoordinate r) (eqn p q) = area p q r := by
  simp only [eqn,map_sub,map_mul,eval_X,eval_C]
  rfl

theorem flip (p q : K × K) : eqn p q = -eqn q p := by
  simp only [eqn,map_sub]
  ring

theorem eqn_mem (p q : K × K) : eqn p q ∈ markedIdeal p := by
  rw [MarkedCenter.vanishes,eval_eqn,left]

theorem eqn_mem_right (p q : K × K) : eqn p q ∈ markedIdeal q := by
  rw [MarkedCenter.vanishes,eval_eqn,right]

theorem neq (h : area p q r ≠ 0) : p ≠ q := by
  intro e
  rw [e,same] at h
  exact h rfl

theorem nonzero (h : area p q r ≠ 0) : eqn p q ≠ 0 := by
  intro e
  have g := eval_eqn p q r
  rw [e,map_zero] at g
  exact h g.symm

theorem degree_le (p q : K × K) : (eqn p q).totalDegree ≤ 1 := by
  unfold eqn
  refine totalDegree_sub _ _ |>.trans (max_le ?_ ?_)
  all_goals
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    apply totalDegree_sub _ _ |>.trans
    rw [totalDegree_C,totalDegree_X]
    decide

theorem degree (h : area p q r ≠ 0) : (eqn p q).totalDegree = 1 := by
  have b := degree_le p q
  by_contra e
  have g := totalDegree_eq_zero_iff_eq_C.mp (show (eqn p q).totalDegree = 0 by omega)
  have a := eval_eqn p q p
  have c := eval_eqn p q r
  rw [left,g,eval_C] at a
  rw [g,eval_C,a] at c
  exact h c.symm

end
end EPI.PlaneLine
