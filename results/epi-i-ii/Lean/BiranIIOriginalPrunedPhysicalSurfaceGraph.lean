import BiranIIOriginalPrunedGraphAfterCenterCut
import BiranIIOriginalCommonPrunedKAlgebra

/-! Lift the exact original pointed graph to the polynomial ring of its
surface chart, on the same pruned common étale base. In the manuscript,
instantiate the chart for mark j by the chart v_(cluster j) and its
labelled coefficient map. No isomorphism to another affine chart is used. -/
namespace BiranII.OriginalPrunedPhysicalSurfaceGraph
open AlgebraicGeometry
open BiranII.OriginalPointedCoordinateRoster BiranII.OriginalPointedCoordinateRosterGamma
open BiranII.OriginalCommonPruningDenominator BiranII.OriginalCommonPrunedChartMaps
open BiranII.OriginalPointedOriginQuotient BiranII.OriginalPointedOriginLocalizedKernel
open BiranII.OriginalPrunedGraphAfterCenterCut BiranII.OriginalCommonPrunedKAlgebra
set_option autoImplicit false
noncomputable section
universe u

variable {k : Type u} [Field k] {n : ℕ}
variable (A : Fin n → Type u) [∀ j, CommRing (A j)] [∀ j, Algebra k (A j)]
variable (coord : ∀ j, MvPolynomial (Fin 2) k →ₐ[k] A j)
variable (rho : ∀ j, A j →ₐ[k] k) (direction : Fin n → Fin 2 → k)
variable (atOrigin : ∀ j (a : Fin 2), rho j (coord j (MvPolynomial.X a)) = 0)
variable [∀ j, Etale (Spec.map (CommRingCat.ofHom (coord j).toRingHom))]
variable (d : ∀ j, A j)

local notation "Loc" => OriginalPrunedCommonRing A coord rho direction atOrigin d
local notation "F" => originalCommonToPrunedChartCoeff A coord rho direction atOrigin d
local notation "pL" => originalPrunedGraphParameterCoeff A coord rho direction atOrigin d
local notation "t" => (pL (Polynomial.X : Polynomial k))
local notation "J" => originalPrunedGraphClosedParameterIdeal A coord rho direction atOrigin d
local notation "kAlg" => originalPrunedKAlgebra A coord rho direction atOrigin d

def originalPrunedPhysicalSurfaceGraph (j : Fin n) : Polynomial (A j) →+* Loc :=
  Polynomial.eval₂RingHom ((F j).comp (algebraMap (A j) (Localization.Away (d j)))) t

local notation "g" => originalPrunedPhysicalSurfaceGraph A coord rho direction atOrigin d

theorem actual_pruned_physical_graph_coefficient (j : Fin n) (x : A j) :
    g j (Polynomial.C x) = F j (algebraMap (A j) (Localization.Away (d j)) x) := by
  change Polynomial.eval₂ ((F j).comp (algebraMap (A j) (Localization.Away (d j))))
    t (Polynomial.C x) = F j (algebraMap (A j) (Localization.Away (d j)) x)
  exact Polynomial.eval₂_C _ _

theorem actual_pruned_physical_graph_parameter (j : Fin n) :
    g j Polynomial.X = t := by
  change Polynomial.eval₂ ((F j).comp (algebraMap (A j) (Localization.Away (d j))))
    t Polynomial.X = t
  exact Polynomial.eval₂_X _ _

theorem actual_pruned_physical_graph_scalars (j : Fin n) (r : k) :
    let _ : Algebra k Loc := kAlg
    g j (Polynomial.C (algebraMap k (A j) r)) = algebraMap k Loc r := by
  let _ : Algebra k Loc := kAlg
  calc
    _ = F j (algebraMap (A j) (Localization.Away (d j)) (algebraMap k (A j) r)) :=
      actual_pruned_physical_graph_coefficient A coord rho direction atOrigin d j (algebraMap k (A j) r)
    _ = F j (algebraMap k (Localization.Away (d j)) r) :=
      congrArg (F j) (IsScalarTower.algebraMap_apply k (A j) (Localization.Away (d j)) r).symm
    _ = _ := actual_pruned_graph_reads_C A coord rho direction atOrigin d j r

theorem actual_pruned_physical_graph_axes (j : Fin n) (a : Fin 2) :
    let _ : Algebra k Loc := kAlg
    g j (Polynomial.C (coord j (MvPolynomial.X a))) = t * algebraMap k Loc (direction j a) :=
  (actual_pruned_physical_graph_coefficient A coord rho direction atOrigin d j
    (coord j (MvPolynomial.X a))).trans
    ((actual_pruned_graph_reads_X A coord rho direction atOrigin d j a).trans
      (mul_comm (pL (Polynomial.C (direction j a))) t))

theorem actual_pruned_physical_graph_closed_cut (j : Fin n)
    (hd : rho j (d j) = 1)
    (hk : RingHom.ker (selectedPrunedResidue (rho j) (d j) hd).toRingHom =
      (selectedOriginIdeal (coord j)).map (algebraMap (A j) (Localization.Away (d j)))) :
    let _ : Algebra k Loc := kAlg
    (Ideal.Quotient.mk J).comp ((g j).comp Polynomial.C) =
      (algebraMap k (Loc ⧸ J)).comp (rho j).toRingHom := by
  let _ : Algebra k Loc := kAlg
  let q : Loc →+* Loc ⧸ J := Ideal.Quotient.mk J
  let a : A j →+* Localization.Away (d j) := algebraMap (A j) (Localization.Away (d j))
  let r := selectedPrunedResidue (rho j) (d j) hd
  have he : q.comp (F j) = ((q.comp pL).comp Polynomial.C).comp r.toRingHom :=
    actual_pruned_graph_closed_cut_eq_named_residue A coord rho direction atOrigin d j hd hk
  apply RingHom.ext
  intro x
  have hx : q (F j (a x)) = q (pL (Polynomial.C (r (a x)))) := RingHom.congr_fun he (a x)
  have hr : r (a x) = rho j x := selected_pruned_residue_original (rho j) (d j) hd x
  change q (g j (Polynomial.C x)) = algebraMap k (Loc ⧸ J) (rho j x)
  calc
    _ = q (F j (a x)) := congrArg q (actual_pruned_physical_graph_coefficient A coord rho direction atOrigin d j x)
    _ = q (pL (Polynomial.C (r (a x)))) := hx
    _ = q (pL (Polynomial.C (rho j x))) := congrArg (fun z : k => q (pL (Polynomial.C z))) hr
    _ = _ := Ideal.Quotient.mk_algebraMap k J (rho j x)

end
end BiranII.OriginalPrunedPhysicalSurfaceGraph
