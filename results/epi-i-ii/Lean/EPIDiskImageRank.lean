import EPIThickeningImage

/-! The exact dimension of the actual restriction image at every order. -/
namespace EPI.Incidence.Coble.TwoWeights.Disk
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open AlgebraicGeometry.Scheme.Modules
open ProjectiveMarks BlowCenter BlowBase Hartogs
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open BiranII Module
open Bridge Seam Smoothing MarkedSlice PowerSeries
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
attribute [local instance] Hartogs.over
variable {K : Type u} [Field K] {b : Ten → PowerSeries K × PowerSeries K}
variable (e : Function.Injective (reduceMarks constantCoeff b)) (D : Div) (w : ℕ)

abbrev imageAt (e : Function.Injective (centres b)) (D : Div) (w : ℕ) :=
  LinearMap.range (restrictTo e D w)

def plane (e : Function.Injective (centres b)) (D : Div) :
    Γ(strict (centres b) D,⊤) →ₗ[K] Bin K :=
  (sections (centres b) D).subtype.comp (planeEquiv e D).toLinearMap

theorem on_image : (imageAt e D w).map (plane e D) = residues D b w := by
  rw [imageAt,← LinearMap.range_comp,← read_range e]
  exact congrArg LinearMap.range (LinearMap.ext (read_apply e D w))

theorem image_rank : finrank K (imageAt e D w) = finrank K (residues D b w) := by
  have g : Function.Injective (plane e D) :=
    (sections (centres b) D).subtype_injective.comp (planeEquiv e D).injective
  rw [← on_image e]
  exact (Submodule.equivMapOfInjective (plane e D) g (imageAt e D w)).finrank_eq

theorem adjacent :
    finrank K (imageAt e D (w+1)) + finrank K (Global D b w) = finrank K (Global D b (w+1)) := by
  rw [image_rank,(sectionsEquiv e D w).finrank_eq,(sectionsEquiv e D (w+1)).finrank_eq]
  exact adjacent_nullities D b w

theorem bounds :
    genericDim (ordersOf D) (D.1.toNat+1) ≤ finrank K (imageAt e D w) ∧
    finrank K (imageAt e D (w+1)) ≤ finrank K (imageAt e D w) := by
  rw [image_rank,image_rank]
  exact ⟨lower_approx _ _ _,Submodule.finrank_mono (residues_mono (Nat.le_succ _))⟩

end
end EPI.Incidence.Coble.TwoWeights.Disk
