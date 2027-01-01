import BiranIIOriginalCommonPointNormalizedReadback
import Mathlib.RingTheory.Localization.Away.Basic

namespace BiranII.OriginalCommonPruningDenominator
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.PointedEtaleGraphRoster BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalPointedCoordinateRoster BiranII.OriginalPointedCoordinateRosterGamma
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u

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

def originalCommonPruningDenominator : G :=
  ∏ j : Fin n, ac j (d j)

abbrev OriginalPrunedCommonRing :=
  Localization.Away (originalCommonPruningDenominator A coord rho direction atOrigin d)

local notation "Delta" => originalCommonPruningDenominator A coord rho direction atOrigin d

theorem actual_pruning_product_at_named_point (hd : ∀ j, rho j (d j) = 1) :
    r0 Delta = 1 := by
  change r0 (∏ j : Fin n, ac j (d j)) = 1
  rw [map_prod]
  apply Finset.prod_eq_one
  intro j _
  exact (RingHom.congr_fun (actual_common_point_reads_original_mark A coord rho direction atOrigin j) (d j)).trans
    (hd j)

theorem actual_pruning_factor_divides_product (j : Fin n) : ac j (d j) ∣ Delta :=
  Finset.dvd_prod_of_mem (fun i : Fin n => ac i (d i)) (Finset.mem_univ j)

end
end BiranII.OriginalCommonPruningDenominator
