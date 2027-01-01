import EPIPaperIRaySmoothChart

/-! The whole numerical fibre, without sign assumptions on the second root. -/
namespace EPI.RayPair
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Pencil
variable (F : Pencil V) {p : V × ℝ} {u w : V} {a t : ℝ}

def slide (p : V × ℝ) (t : ℝ) := (p.1 + t • F.L, p.2-t)

theorem slide_zero (p : V × ℝ) : F.slide p 0 = p := by
  simp [slide]

theorem slide_eq (p : V × ℝ) : F.slide p t = p ↔ t = 0 := by
  refine ⟨fun h => ?_,fun r => by rw [r,slide_zero]⟩
  have g := congrArg Prod.snd h
  exact sub_eq_self.mp g

theorem slide_project (p : V × ℝ) (t : ℝ) :
    F.project (F.slide p t) = F.project p := by
  simp only [slide,project,line,sub_smul]
  abel

theorem on_fibre {q : V × ℝ} (e : F.project q = F.project p) :
    q = F.slide p (p.2-q.2) := by
  refine Prod.ext ?_ (by simp [slide])
  change q.1 = p.1 + (p.2-q.2) • F.L
  have r := F.remove_shift p q
  rw [e,F.centered] at r
  exact r.symm

theorem slide_mem (h : p ∈ F.source) (t : ℝ) :
    F.slide p t ∈ F.source ↔ t * (2*F.J F.L p.1 + t*F.sq F.L) = 0 := by
  have a : F.J F.K (F.slide p t).1 = 0 := by simp [slide,F.perp,h.1]
  change _ ∧ _ ∧ _ ↔ _
  rw [a,slide_project,h.2.2]
  simp only [slide,sq_step,h.2.1,F.sym p.1 F.L,true_and,and_true]
  rw [show 0 + 2*t*F.J F.L p.1 + t^2*F.sq F.L = t*(2*F.J F.L p.1+t*F.sq F.L) by ring]

def jump (p : V × ℝ) := -2*F.J F.L p.1 / F.sq F.L

def reflected (p : V × ℝ) := F.slide p (F.jump p)

theorem other_mem (h : p ∈ F.source) (r : F.sq F.L ≠ 0) :
    F.reflected p ∈ F.source := by
  apply (F.slide_mem h _).mpr
  rw [jump,div_mul_cancel₀ _ r]
  ring

theorem fibre (h : p ∈ F.source) (r : F.sq F.L ≠ 0) {q : V × ℝ} :
    q ∈ F.source ∧ F.project q = F.project p ↔ q = p ∨ q = F.reflected p := by
  constructor
  · rintro ⟨u,e⟩
    have b := F.on_fibre e
    have z := u
    rw [b,F.slide_mem h,mul_eq_zero] at z
    rcases z with z|z
    · left
      rw [b,z,F.slide_zero]
    right
    have j : p.2-q.2 = F.jump p := by
      rw [jump,eq_div_iff r]
      linarith
    rw [b,j]
    rfl
  rintro (rfl|rfl)
  · exact ⟨h,rfl⟩
  exact ⟨F.other_mem h r,F.slide_project _ _⟩

end Pencil

end
end EPI.RayPair
