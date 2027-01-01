import EPIPlaneTestOnOneArc

/-! Reaching the expected rank at a single finite order certifies exactness and all later orders. -/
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


def Optimal (e : Function.Injective (centres b)) (D : Div) (w : ℕ) : Prop :=
  Whole e D w ∧
  finrank K (imageAt e D w) = genericDim (ordersOf D) (D.1.toNat+1) ∧
  planeDim (ordersOf D) (reduceMarks (IntegralSpecialization.inc K) b) (D.1.toNat+1) =
    genericDim (ordersOf D) (D.1.toNat+1) ∧
  ∀ k : ℕ, finrank K (Global D b (w+k)) =
    finrank K (Global D b w) + k * genericDim (ordersOf D) (D.1.toNat+1)

theorem optimal {M : ℕ} (a : Estimate e D w M) (t : M ≤ (euler D).toNat) :
    Optimal e D w := by
  have u := a.upper.trans_eq (a.full t).1
  obtain ⟨l,g,f⟩ := minimum e u
  exact ⟨l,le_antisymm u a.lower,g,f⟩

end
end EPI.Incidence.Coble.TwoWeights.Disk
