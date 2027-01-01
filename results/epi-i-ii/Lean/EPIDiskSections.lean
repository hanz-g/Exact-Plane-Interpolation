import EPIMarkedKernelEquiv
import EPIPaperIOrdinarySections
import EPIDiskKernel
import Mathlib.Algebra.Algebra.RestrictScalars

/-! Compute the actual sections of the twisted line on the marked
surface over the w+1 truncation using the finite coefficient space. -/
namespace EPI.Incidence.Coble.TwoWeights.Disk
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open ProjectiveMarks BlowCenter BlowBase Hartogs
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Bridge Smoothing MarkedSlice PowerSeries
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
attribute [local instance] Hartogs.over
variable {K : Type u} [Field K] {b : Ten → PowerSeries K × PowerSeries K}
variable (e : Function.Injective (reduceMarks constantCoeff b)) (D : Div) (w : ℕ)

theorem mark_change {R S : Type u} [CommRing R] [CommRing S]
    (π : R →+* S) (y : Ten → R × R) :
    PlaneBase.change π (coordinates y) = coordinates (reduceMarks π y) := by
  funext j i
  fin_cases i <;> rfl

include e in
theorem series_sep : Separated (coordinates b) := by
  have d := Hartogs.separate e
  rw [← mark_change] at d
  intro j k h
  obtain ⟨i,t⟩ := d h
  exact ⟨i,PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [map_sub];exact t)⟩

include e in
theorem disk_sep : Separated (coordinates (marks b w)) :=
  (mark_change (cut K w) b) ▸ PlaneBase.apart (cut K w) (series_sep e)

abbrev Global (D : Div) (b : Ten → PowerSeries K × PowerSeries K) (w : ℕ) :=
  RestrictScalars K (Base K w) Γ(strict (marks b w) D,⊤)

def sectionsEquiv : Global D b w ≃ₗ[K] jetSpace D b w := by
  let M := Γ(strict (marks b w) D,⊤)
  letI := Module.restrictScalars K (Base K w) M
  have := IsScalarTower.restrictScalars K (Base K w) M
  exact ((kernelEquiv (disk_sep e w) D).restrictScalars K).trans (rowsEquiv D b w).symm

end
end EPI.Incidence.Coble.TwoWeights.Disk
