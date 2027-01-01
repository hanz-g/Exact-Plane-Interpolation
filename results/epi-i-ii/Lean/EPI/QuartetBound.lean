import EPI.QuartetMarks

/-! The conic degree bound from repeated forced edges, including zero orders. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

variable {x y z t r : ℕ}

theorem peel (h : General a b c d) (u : Marks a b c d x y z t f) (nz : f ≠ 0)
    (hb : f.totalDegree < x+y) :
    ∃ g : R K, g ≠ 0 ∧ f = eqn a b * g ∧ g.totalDegree+1 = f.totalDegree ∧
      Marks a b c d (x-1) (y-1) z t g := by
  obtain ⟨g,rfl⟩ := forced (neq h.abc) u.one u.two hb
  have ng : g ≠ 0 := fun e => nz (by rw [e,mul_zero])
  refine ⟨g,ng,rfl,?_,?_,?_,(off h.abc z).mp u.three,(off h.abd t).mp u.four⟩
  · rw [totalDegree_mul_of_isDomain (nonzero h.abc) ng,PlaneLine.degree h.abc,add_comm]
  · cases x with
    | zero => simp
    | succ x => exact drop (neq h.abc) u.one
  · cases y with
    | zero => simp
    | succ y => exact drop_right (neq h.abc) u.two

theorem twice_degree (h : General a b c d) (u : Marks a b c d x y z t f) (nz : f ≠ 0) :
    x+y+z+t ≤ 2*f.totalDegree := by
  generalize e : f.totalDegree = D
  induction D using Nat.strong_induction_on generalizing x y z t f with
  | ind D ih =>
    by_cases v : f.totalDegree < x+y
    · obtain ⟨g,ng,_,hg,ug⟩ := peel h u nz v
      have := ih g.totalDegree (by omega) ug ng rfl
      omega
    by_cases w : f.totalDegree < z+t
    · obtain ⟨g,ng,_,hg,ug⟩ := peel h.opp u.opp nz w
      have := ih g.totalDegree (by omega) ug.opp ng rfl
      omega
    omega

theorem peel_many (h : General a b c d) (r : ℕ)
    (u : Marks a b c d x y z t f) (nz : f ≠ 0) (hb : f.totalDegree + r ≤ x+y) :
    ∃ g : R K, g ≠ 0 ∧ f = eqn a b ^ r * g ∧ g.totalDegree+r = f.totalDegree ∧
      Marks a b c d (x-r) (y-r) z t g := by
  induction r generalizing x y f with
  | zero => exact ⟨f,nz,by simp,rfl,u⟩
  | succ r ih =>
    obtain ⟨g,ng,rfl,hg,ug⟩ := peel h u nz (by omega)
    obtain ⟨w,nw,hw,dw,uw⟩ := ih ug ng (by omega)
    refine ⟨w,nw,by rw [hw,pow_succ',mul_assoc],by omega,?_⟩
    rwa [show x-(r+1) = x-1-r from by omega,show y-(r+1) = y-1-r from by omega]

theorem no_lower (h : General a b c d) (hd : 2*r < x+y+z+t) :
    Leading.symbol (weights x y z t) (sites a b c d) r = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  obtain ⟨f,bnd,u,rfl⟩ := (Leading.mem_symbol ..).mp hg
  by_cases nz : f = 0
  · simp [nz]
  have := twice_degree h (marks_iff.mpr u) nz
  omega

end
end EPI.Quartet
