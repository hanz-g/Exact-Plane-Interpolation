import EPI.AdjointProperTests

/-! The isotropic intersection conditions give the upper bound for ordinary points without an
additional vanishing or rank hypothesis. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

open EPI.Quartet.Criteria EPI.Endpoint
variable {ι : Type*} [Fintype ι] (p : ι → K × K) (w : ι → ℕ)

theorem plane_endpoints [Infinite K] (hp : Function.Injective p) (a : PointNef p w)
    (b : PointNef p (above w)) (s : Special (planeDim w p) (jetLength w) d) :
    (Estimate (planeDim w p) (jetLength w) d (normSq w) (total w) ∨
      Estimate (planeDim w p) (jetLength w) d (normSq (above w)) (total w+Fintype.card ι)) ∧
    Estimate (planeDim w p) (jetLength w) d (normSq w) (total w+Fintype.card ι) := by
  have T := proper_tests p w hp a b
  rw [above_norm]
  exact ⟨T.either_bound (proper_profile p w) s,T.bound (proper_profile p w) s⟩

theorem surj [Infinite K] (hp : Function.Injective p)
    (a : PointNef p (above w)) (b : normSq (above w) < (d+3)^2) :
    Function.Surjective (atSites w p (d+1)) := by
  have e := proper_high p w hp a b
  have t := (atSites w p (d+1)).finrank_range_add_finrank_ker
  rw [lower_dimension] at t
  unfold planeDim at e
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_of_le_of_finrank_le le_top
  rw [finrank_top,target_dimension]
  omega

end
end EPI.Adjoint
