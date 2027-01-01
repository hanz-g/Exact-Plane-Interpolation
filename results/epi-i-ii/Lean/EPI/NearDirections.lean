import EPI.NearFactors

/-! The three actual directions are distinct and prime in both quartet
configurations. This includes vertical directions over the given field. -/
namespace EPI.Adjoint.Near
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Criteria EPI.PlaneLine
variable {K : Type*} [Field K] {a b c d x : K × K} {f g l : R K} {n m j : ℕ}

variable (o : Cluster K)

abbrev A := top 1 (eqn o.a o.b)
abbrev B := top 1 (eqn o.a o.c)
abbrev D := top 1 (o.v.edge o.a o.b o.c o.d)

theorem primeA : Prime (A o) := factor_prime (neq o.general.abc)
theorem primeB : Prime (B o) := factor_prime (neq o.general.ac.abc)
theorem primeD : Prime (D o) := by
  unfold D Diagram.edge
  split
  · exact factor_prime (neq o.general.ad.abc)
  · exact factor_prime (neq o.general.bc.abc)

theorem apart (e : top 1 (eqn a b) ∣ top 1 (eqn c d)) :
    (d.1-c.1)*(b.2-a.2) - (d.2-c.2)*(b.1-a.1) = 0 := by
  rw [leading,leading] at e
  have y := map_dvd (eval (markCoordinate (b-a))) e
  rw [eval_eqn,eval_eqn,PlaneLine.right,zero_dvd_iff] at y
  simpa [PlaneLine.area] using y

theorem not_BA : ¬B o ∣ A o := by
  intro t
  exact o.general.abc (apart t)

theorem not_DA : ¬D o ∣ A o := by
  intro t
  apply o.general.abd
  unfold D Diagram.edge at t
  split at t
  · exact apart t
  · exfalso
    apply o.general.abc
    unfold PlaneLine.area
    linear_combination apart t

theorem not_DB : ¬D o ∣ B o := by
  intro t
  unfold D Diagram.edge at t
  split at t
  · exact o.general.ac.back.abc (apart t)
  · apply o.general.abc
    unfold PlaneLine.area
    linear_combination apart t

end
end EPI.Adjoint.Near
