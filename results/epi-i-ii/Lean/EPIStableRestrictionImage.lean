import EPIDiskImageRank
import EPIPaperIExpectedFromResiduals

/-! Attaining the lower bound at one finite order stabilizes every later image. -/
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


theorem plane_injective (D : Div) : Function.Injective (plane e D) :=
  (sections (centres b) D).subtype_injective.comp (planeEquiv e D).injective

theorem at_minimum (h : finrank K (imageAt e D w) ≤ finrank K (extending D b)) :
    residues D b w = extending D b := by
  rw [image_rank] at h
  exact (Submodule.eq_of_le_of_finrank_le (extending_le_residues _ _ _) h).symm

theorem stable (h : finrank K (imageAt e D w) ≤ finrank K (extending D b)) (n : ℕ)
    (hn : w ≤ n) :
    imageAt e D n = imageAt e D w ∧
    ∀ g, g ∈ imageAt e D n ↔ plane e D g ∈ extending D b := by
  have a := at_minimum e h
  have c : residues D b n = extending D b :=
    le_antisymm ((residues_mono hn).trans a.le) (extending_le_residues _ _ _)
  constructor
  · apply Submodule.map_injective_of_injective (plane_injective e D)
    rw [on_image,on_image,a,c]
  intro g
  rw [← c,← on_image e]
  exact ⟨fun u => ⟨g,u,rfl⟩,fun ⟨r,x,t⟩ => plane_injective e D t ▸ x⟩

theorem sharp (d : 0 ≤ D.1) (h : finrank K (imageAt e D w) ≤ (euler D).toNat) :
    finrank K (imageAt e D w) = finrank K (extending D b) ∧
    finrank K (extending D b) = genericDim (ordersOf D) (D.1.toNat+1) ∧
    genericDim (ordersOf D) (D.1.toNat+1) = (euler D).toNat ∧
    PrimeTest (ordersOf D) (D.1.toNat+1) := by
  have l := jet_euler d
  have s := expected_le (D.1.toNat+1) (ordersOf D)
  have t := extending_lower D b
  have u : finrank K (extending D b) ≤ finrank K (imageAt e D w) := by
    rw [image_rank]
    exact Submodule.finrank_mono (extending_le_residues _ _ _)
  exact ⟨by omega,by omega,by omega,(upper_exact d (by omega)).2⟩

end
end EPI.Incidence.Coble.TwoWeights.Disk
