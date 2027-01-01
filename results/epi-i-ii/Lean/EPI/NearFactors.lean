import EPI.AdjointProperBound

/-! Linear factors attached to the actual directions on the first
exceptional curve. Use the coordinate ring of a line for primality. -/
namespace EPI.Adjoint.Near
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Criteria EPI.PlaneLine
variable {K : Type*} [Field K] {a b c d x : K × K} {f g l : R K} {n m j : ℕ}

theorem restriction (a b : K × K) : PlaneLine.restrict a b (eqn a b) = 0 := by
  simp only [eqn,map_sub,map_mul,restrict_C,restrict_x,restrict_y,coord]
  ring

theorem line_prime (e : a ≠ b) : Prime (eqn a b) := by
  have h : eqn a b ≠ 0 := by
    intro t
    have z (r : K × K) := eval_eqn a b r
    have u := z (a.1+1,a.2)
    have v := z (a.1,a.2+1)
    simp only [t,map_zero,PlaneLine.area] at u v
    exact e (Prod.ext (by linear_combination v) (by linear_combination -u))
  have w : ¬ IsUnit (eqn a b) := by
    intro u
    have y := u.map (PlaneLine.restrict a b)
    rw [restriction] at y
    exact not_isUnit_zero y
  refine ⟨h,w,?_⟩
  intro u v r
  have y := map_dvd (PlaneLine.restrict a b) r
  rw [restriction,map_mul,zero_dvd_iff,mul_eq_zero] at y
  exact y.imp (factor e u) (factor e v)

theorem leading (a b : K × K) : top 1 (eqn a b) = eqn 0 (b-a) := by
  have k : top 1 (X (0:Fin 2) : R K) = X 0 := homogeneousComponent_eq_self (isHomogeneous_X ..)
  have l : top 1 (X (1:Fin 2) : R K) = X 1 := homogeneousComponent_eq_self (isHomogeneous_X ..)
  have t (u : K) : top 1 (C u : R K) = 0 := homogeneousComponent_eq_zero _ _ (by simp)
  rw [eqn,eqn,map_sub (top 1),← smul_eq_C_mul,← smul_eq_C_mul,map_smul,map_smul,
    map_sub (top 1),map_sub (top 1),l,k,t,t]
  simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero,sub_zero,map_zero,smul_eq_C_mul]

theorem factor_prime (e : a ≠ b) : Prime (top 1 (eqn a b)) := by
  rw [leading]
  exact line_prime (Ne.symm (sub_ne_zero.mpr e.symm))

end
end EPI.Adjoint.Near
