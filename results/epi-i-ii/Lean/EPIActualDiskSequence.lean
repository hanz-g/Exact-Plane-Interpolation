import EPIDiskImageRank

/-! The section sequence on the successive marked surfaces is exact. -/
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

def multiply : Global D b w →ₗ[K] Global D b (w+1) :=
  (sectionsEquiv e D (w+1)).symm.toLinearMap.comp
    (((prepend K D w).comp ((jetSpace D b w).subtype.comp
      (sectionsEquiv e D w).toLinearMap)).codRestrict _ (by
        intro s
        refine (show jetSpace D b (w+1) ⊓ LinearMap.ker (residueRows K D (w+1)) ≤
          jetSpace D b (w+1) from inf_le_left) ?_
        rw [kernel_step]
        exact ⟨_,(sectionsEquiv e D w s).property,rfl⟩))

theorem shift (s : Global D b w) :
    (sectionsEquiv e D (w+1) (multiply e D w s)).val =
      prepend K D w (sectionsEquiv e D w s).val :=
  congrArg Subtype.val ((sectionsEquiv e D (w+1)).apply_symm_apply _)

theorem multiply_injective : Function.Injective (multiply e D w) := by
  intro s t h
  apply (sectionsEquiv e D w).injective
  apply Subtype.ext
  apply prepend_injective K D w
  rw [← shift,← shift,h]

theorem exact : Function.Exact (multiply e D w) (restrictTo e D (w+1)) := by
  intro s
  have r : restrictTo e D (w+1) s = 0 ↔
      (sectionsEquiv e D (w+1) s).val ∈
        jetSpace D b (w+1) ⊓ LinearMap.ker (residueRows K D (w+1)) := by
    rw [Submodule.mem_inf,and_iff_right (sectionsEquiv e D (w+1) s).property,
      LinearMap.mem_ker,← (planeEquiv e D).injective.eq_iff,map_zero,← Subtype.val_injective.eq_iff,
      read_apply]
    rfl
  rw [r,kernel_step]
  constructor
  · rintro ⟨t,ht,u⟩
    obtain ⟨y,hy⟩ := (sectionsEquiv e D w).surjective ⟨t,ht⟩
    refine ⟨y,(sectionsEquiv e D (w+1)).injective (Subtype.ext ?_)⟩
    rw [shift,hy]
    exact u
  · rintro ⟨t,rfl⟩
    exact ⟨_,(sectionsEquiv e D w t).property,(shift e D w t).symm⟩

end
end EPI.Incidence.Coble.TwoWeights.Disk
