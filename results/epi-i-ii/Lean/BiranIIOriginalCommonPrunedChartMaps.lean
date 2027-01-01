import BiranIIOriginalCommonPruningDenominator
import BiranIIOriginalPointedOriginLocalizedKernel

namespace BiranII.OriginalCommonPrunedChartMaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.PointedEtaleGraphRoster BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalPointedCoordinateRoster BiranII.OriginalPointedCoordinateRosterGamma
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u

open BiranII.OriginalPointedOriginLocalizedKernel
open BiranII.OriginalCommonPruningDenominator
open BiranII.OriginalCommonPointNormalizedReadback

variable {k : Type u} [Field k] {n : ℕ}
variable (A : Fin n → Type u) [∀ j, CommRing (A j)] [∀ j, Algebra k (A j)]
variable (coord : ∀ j, MvPolynomial (Fin 2) k →ₐ[k] A j)
variable (rho : ∀ j, A j →ₐ[k] k) (direction : Fin n → Fin 2 → k)
variable (atOrigin : ∀ j (axis : Fin 2), rho j (coord j (MvPolynomial.X axis)) = 0)
variable [∀ j, Etale (Spec.map (CommRingCat.ofHom (coord j).toRingHom))]

local notation "P" => originalCommonCoordinateRoster A coord rho direction atOrigin
private abbrev commonPruningGamma : CommRingCat.{u} := Γ((P).cover.obj, ⊤)
local notation "G" => commonPruningGamma A coord rho direction atOrigin
local notation "ac" => originalCommonChartCoeff A coord rho direction atOrigin

variable (d : ∀ j, A j)
local notation "r0" => originalCommonPointCoeff A coord rho direction atOrigin

local notation "Delta" => originalCommonPruningDenominator A coord rho direction atOrigin d
local notation "Loc" => OriginalPrunedCommonRing A coord rho direction atOrigin d

def originalCommonPrunedPoint (hd : ∀ j, rho j (d j) = 1) : Loc →+* k :=
  IsLocalization.Away.lift Delta (g := r0) (by
    rw [actual_pruning_product_at_named_point A coord rho direction atOrigin d hd]
    exact isUnit_one)

def originalCommonToPrunedChartCoeff (j : Fin n) : Localization.Away (d j) →+* Loc :=
  IsLocalization.Away.lift (d j) (g := (algebraMap G Loc).comp (ac j))
    (isUnit_of_dvd_unit
      (map_dvd (algebraMap G Loc) (actual_pruning_factor_divides_product A coord rho direction atOrigin d j))
      (IsLocalization.Away.algebraMap_isUnit Delta))

theorem actual_pruned_point_on_original_base (hd : ∀ j, rho j (d j) = 1) (z : G) :
    originalCommonPrunedPoint A coord rho direction atOrigin d hd (algebraMap G Loc z) = r0 z :=
  IsLocalization.Away.lift_eq Delta _ z

theorem actual_pruned_chart_on_original_chart (j : Fin n) (z : A j) :
    originalCommonToPrunedChartCoeff A coord rho direction atOrigin d j
      (algebraMap (A j) (Localization.Away (d j)) z) = algebraMap G Loc (ac j z) :=
  IsLocalization.Away.lift_eq (d j) _ z

theorem actual_pruned_mark_is_same_residue (hd : ∀ j, rho j (d j) = 1) (j : Fin n) :
    (originalCommonPrunedPoint A coord rho direction atOrigin d hd).comp
      (originalCommonToPrunedChartCoeff A coord rho direction atOrigin d j) =
        (selectedPrunedResidue (rho j) (d j) (hd j)).toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (d j))
  apply RingHom.ext
  intro a
  change originalCommonPrunedPoint A coord rho direction atOrigin d hd
    (originalCommonToPrunedChartCoeff A coord rho direction atOrigin d j
      (algebraMap (A j) (Localization.Away (d j)) a)) =
    selectedPrunedResidue (rho j) (d j) (hd j)
      (algebraMap (A j) (Localization.Away (d j)) a)
  exact (congrArg (originalCommonPrunedPoint A coord rho direction atOrigin d hd)
    (actual_pruned_chart_on_original_chart A coord rho direction atOrigin d j a)).trans
    ((actual_pruned_point_on_original_base A coord rho direction atOrigin d hd (ac j a)).trans
      ((RingHom.congr_fun (actual_common_point_reads_original_mark A coord rho direction atOrigin j) a).trans
        (selected_pruned_residue_original (rho j) (d j) (hd j) a).symm))

end
end BiranII.OriginalCommonPrunedChartMaps
