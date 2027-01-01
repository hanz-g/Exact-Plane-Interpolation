import EPI.ConicPure

/-! The sole geometric identity needed for the polar leading vectors
is in Seed.initial, where the first pole appears. Every subsequent
pure power acquires a factor X² in the normalized limit. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar
variable {e : ℕ}
namespace Seed
variable (s : Seed K e) {j : ℕ}

theorem initial_correction :
    s.correction 0 (s.base 0) (s.base 1) 0 = s.limit 1 0 := by
  simpa [correction,B,delta_zero,A,scaled,factor,mono,degree,limit] using s.initial

theorem pure_start : s.Good 1 0 := by
  have a : 0 ≤ degree e 0 := Nat.zero_le _
  have b : 1 ≤ degree e 0 := by unfold degree;omega
  exact ⟨_,s.correct_regular 0 (s.at_base _ a).1 (s.at_base _ b).1,
    s.correct_lift (s.base_lifts _ a) (s.base_lifts _ b),fun _ => s.initial_correction⟩

theorem limit_step (hm : 0 < m) :
    s.X^2 * s.limit m 0 = s.limit (m+1) 0 := by
  simp only [limit,Nat.sub_zero,degree_succ]
  rw [show degree e m + 2 - 4 = (degree e m - 4)+2 by unfold degree;omega,
    pow_add s.X]
  ring

theorem pure_step (hm : 0 < m) (a : s.Good m 0) (b : s.Good m 1) :
    s.Good (m+1) 0 := by
  obtain ⟨y,u,h,r⟩ := a
  obtain ⟨z,v,k,_⟩ := b
  refine ⟨_,s.correct_regular m u v,s.correct_lift h k,fun _ => ?_⟩
  have e : s.factor m 0 = 0 := by
    rw [factor,delta_zero,zero_pow (by omega : m-(m-1) ≠ 0)]
  rw [correction,B,delta_zero,zero_mul,add_zero,e,zero_mul,sub_zero,s.scaled_zero hm,
    mul_zero,add_zero,r hm,s.limit_step hm]

theorem pure (m : ℕ) (ih : ∀ j ≤ degree e m, s.Good m j) : s.Good (m+1) 0 := by
  by_cases h : m = 0
  · subst m;exact s.pure_start
  exact s.pure_step (Nat.pos_of_ne_zero h) (ih _ (Nat.zero_le _)) (ih _ (by unfold degree;omega))

end Seed

end
end EPI.Quartet.Conic
