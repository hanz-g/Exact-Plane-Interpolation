import EPIPaperICriticalActualRelativeWeightedBaseOffSupport
import EPIPaperICriticalActualRelativeReesSecondWeightedSheaf
import EPIPaperICriticalActualRelativeReesSecondMarkedCover

/-! The off-centre arm of the actual second-order cover is unconstrained
by the same weighted ideal sheaf. This is a consequence of the literal
base support computation and actual pullback of supports. -/
namespace EPIPaperI.CriticalActualRelativeReesSecondWeightedOffCenterOpen
open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesOffCenterArm
open EPIPaperI.CriticalActualRelativeWeightedBaseOffSupport
open EPIPaperI.CriticalActualRelativeReesSecondOpenChart
open EPIPaperI.CriticalActualRelativeReesSecondAmbientPolynomial
open EPIPaperI.CriticalActualRelativeReesSecondWeightedSheaf
open EPIPaperI.CriticalActualRelativeReesSecondMarkedCover
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false

universe u
variable {k : Type u} [Field k]

theorem original_second_weighted_support_avoids_cover_off_center
    (p : Marks k) (n : Fin 10 → ℕ) :
    originalSecondOffCenterOpen p ≤ (originalSecondWeightedSheaf p n).support.compl := by
  let Y := OriginalReesSecond p
  let U : Y.Opens := originalSecondOffCenterOpen p
  let f := originalReesSecondToPlane p
  let B : (Spec (CommRingCat.of (Plane k))).IdealSheafData := Scheme.IdealSheafData.ofIdealTop
    ((∏ j : Fin 10, (mark p j) ^ n j).map
      (Scheme.ΓSpecIso (CommRingCat.of (Plane k))).inv.hom)
  have hB : relativeCenterComplement p ≤ B.support.compl :=
    original_relative_weighted_base_support_avoids_off_center p n
  change U ≤ (B.comap f).support.compl
  rw [Scheme.IdealSheafData.support_comap]
  intro x hx
  change f x ∈ B.support.compl
  have hx' : f x ∈ relativeCenterComplement p := hx
  exact hB hx'

theorem original_second_weighted_sections_top_off_center
    (p : Marks k) (n : Fin 10 → ℕ) :
    (originalSecondWeightedSheaf p n).sections (originalSecondOffCenterOpen p) = ⊤ := by
  let J := originalSecondWeightedSheaf p n
  let U := originalSecondOffCenterOpen p
  have h : (1 : Γ(OriginalReesSecond p, U)) ∈ J.sections U :=
    (J.one_mem_sections_iff_le_support_compl U).mpr
      (original_second_weighted_support_avoids_cover_off_center p n)
  exact (J.sections U).eq_top_of_isUnit_mem h isUnit_one

end EPIPaperI.CriticalActualRelativeReesSecondWeightedOffCenterOpen
