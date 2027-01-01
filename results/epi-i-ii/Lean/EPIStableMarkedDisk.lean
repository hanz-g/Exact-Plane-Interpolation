import EPIFullDiskSpecialization
import EPIThickeningGrowth

/-! An equality of dimensions at one finite stage gives an extension over the actual marked surface over k[[t]]. -/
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


def Whole (e : Function.Injective (centres b)) (D : Div) (w : ℕ) : Prop :=
  ∃ j : Γ(strict b D,⊤) → Γ(strict (centres b) D,⊤), ByRestriction constantCoeff D j ∧
    ∀ n ≥ w, imageAt e D n = imageAt e D w ∧ ∀ g, g ∈ imageAt e D n ↔ ∃ u, j u = g

theorem whole (h : finrank K (imageAt e D w) ≤ finrank K (extending D b)) :
    Whole e D w := by
  obtain ⟨j,r,l⟩ := extends_iff e D
  refine ⟨j,r,fun n hn => ?_⟩
  obtain ⟨u,t⟩ := stable e h n hn
  exact ⟨u,fun g => (t g).trans (l g)⟩

theorem minimum (h : finrank K (imageAt e D w) ≤ genericDim (ordersOf D) (D.1.toNat+1)) :
    Whole e D w ∧
    planeDim (ordersOf D) (reduceMarks (IntegralSpecialization.inc K) b) (D.1.toNat+1) =
      genericDim (ordersOf D) (D.1.toNat+1) ∧
    ∀ k : ℕ, finrank K (Global D b (w+k)) =
      finrank K (Global D b w) + k * genericDim (ordersOf D) (D.1.toNat+1) := by
  have t := h.trans (extending_lower D b)
  have u : finrank K (imageAt e D w) = finrank K (extending D b) := by
    rw [image_rank,at_minimum e t]
  have f := le_antisymm (u.ge.trans h) (extending_lower D b)
  refine ⟨whole e t,(extending_dimension D b).symm.trans f,fun k => ?_⟩
  exact (linear_growth e t k).trans (congrArg (fun r => finrank K (Global D b w) + k*r) f)

end
end EPI.Incidence.Coble.TwoWeights.Disk
