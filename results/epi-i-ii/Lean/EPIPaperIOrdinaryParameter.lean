import EPIPaperICurveOpenPoints
import EPIPlaneCenteredSeries

/-! The original slow equation acts as an étale coordinate away from a proper closed subset of the fast curve. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap
variable {K : Type*} [Field K] {X : Type*}
  {V : Type*} [AddCommGroup V] [Module K V]
  {W : Type*} [AddCommGroup W] [Module K W]


open BiranII
variable {H : Type*} [AddCommGroup H] [Module K H]
  {J : Type*} [AddCommGroup J] [Module K J] {k e a : ℕ}


open PowerSeries

open MvPolynomial EPI.Incidence.Coble
variable {f s g : Forms K}
    {ρ : Coord f →ₐ[K] PowerSeries K} {Q : Fin 2 → K}


open EPI.Incidence EPI.Incidence.Marked EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Incidence.Coble.MarkedMeet EPI.Incidence.Coble.FastSmooth
open EPIOneMarkedRees EPI.PolynomialJet
variable {v : Ten → K × K} {P : Fin 2 → K}

theorem crossing_jac (m : MarkedMeet.Crossing v f s P) : eval P (jac f s) ≠ 0 := by
  intro h
  rw [jac_apply,map_sub,map_mul,map_mul,sub_eq_zero] at h
  apply m.2.2.2
  intro i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact (mul_comm _ _).trans (h.symm.trans (mul_comm _ _))
  · exact (mul_comm _ _).trans (h.trans (mul_comm _ _))
  · rfl

theorem jac_nonzero (m : MarkedMeet.Crossing v f s P) : res f (jac f s) ≠ 0 := by
  intro e
  obtain ⟨w,r⟩ := res_zero.mp e
  exact crossing_jac m (by rw [r,map_mul,m.2.1,zero_mul])

theorem moved_cross (outside : ∀ i, Q ≠ markCoordinate (v i)) (h : eval Q f = 0)
    (e : eval Q (jac f s) ≠ 0) :
    MarkedMeet.Crossing v (s - MvPolynomial.C (eval Q s)) f Q := by
  refine ⟨outside,by rw [map_sub,eval_C,sub_self],h,?_⟩
  intro ht
  apply e
  have a := ht 0 1
  simp only [map_sub,pderiv_C,sub_zero] at a
  rw [jac_apply,map_sub,map_mul,map_mul,a,sub_self]

end
end EPI.MovingZero
