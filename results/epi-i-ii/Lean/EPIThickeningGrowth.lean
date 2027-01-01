import EPIStableRestrictionImage

/-! Once the correct dimension is reached the length function is affine at every later order. -/
namespace EPI.Incidence.Coble.TwoWeights.Disk
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open AlgebraicGeometry.Scheme.Modules
open ProjectiveMarks BlowCenter BlowBase Hartogs
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open BiranII Module IntegralSpecialization
open Bridge Seam Smoothing MarkedSlice PowerSeries
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
attribute [local instance] Hartogs.over
variable {K : Type u} [Field K] {b : Ten → PowerSeries K × PowerSeries K}
variable (e : Function.Injective (centres b)) {D : Div} {w : ℕ}


private theorem step_sum (F : ℕ → ℕ) (r n : ℕ) (step : ∀ i ≥ n, r + F i = F (i+1))
    (k : ℕ) : F (n+k) = F n + k*r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ,← step (n+k) (Nat.le_add_right _ _),ih,Nat.succ_mul]
    omega

theorem linear_growth (h : finrank K (imageAt e D w) ≤ finrank K (extending D b)) (k : ℕ) :
    finrank K (Global D b (w+k)) =
      finrank K (Global D b w) + k * finrank K (extending D b) := by
  have u : finrank K (imageAt e D w) = finrank K (extending D b) := by
    rw [image_rank,at_minimum e h]
  refine step_sum (fun i => finrank K (Global D b i)) _ w ?_ k
  intro i hi
  have t := adjacent e D i
  rw [(stable e h (i+1) (Nat.le_succ_of_le hi)).1,u] at t
  exact t

end
end EPI.Incidence.Coble.TwoWeights.Disk
