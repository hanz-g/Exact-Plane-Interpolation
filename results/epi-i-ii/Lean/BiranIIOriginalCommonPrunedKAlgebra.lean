import BiranIIOriginalCommonPrunedChartMaps

namespace BiranII.OriginalCommonPrunedKAlgebra
open AlgebraicGeometry
open BiranII.PointedEtaleGraphRoster BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalPointedCoordinateRoster BiranII.OriginalPointedCoordinateRosterGamma
open BiranII.OriginalCommonPruningDenominator BiranII.OriginalCommonPrunedChartMaps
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

local notation "P" => originalCommonCoordinateRoster A coord rho direction atOrigin

private abbrev commonPrunedKBaseGamma : CommRingCat.{u} :=
  Γ((P).cover.obj, ⊤)

local notation "G" => commonPrunedKBaseGamma A coord rho direction atOrigin
local notation "Loc" => OriginalPrunedCommonRing A coord rho direction atOrigin d
local notation "pc" => originalCommonParameterCoeff A coord rho direction atOrigin
local notation "F" => originalCommonToPrunedChartCoeff A coord rho direction atOrigin d

/-- The coefficient structure on the actual pruned original base, through its original parameter. -/
abbrev originalPrunedKAlgebra : Algebra k Loc :=
  ((algebraMap G Loc).comp (RingHom.comp pc Polynomial.C)).toAlgebra

local notation "kAlg" => originalPrunedKAlgebra A coord rho direction atOrigin d

/-- The original localized chart arrow, with its forced scalar compatibility. -/
def originalPrunedGraphAlgHom (j : Fin n) :
    let _ : Algebra k Loc := kAlg
    Localization.Away (d j) →ₐ[k] Loc :=
  let _ : Algebra k Loc := kAlg
  { F j with
    commutes' := fun b => by
      let ac := originalCommonChartCoeff A coord rho direction atOrigin j
      let jl := algebraMap G Loc
      have hc : coord j (MvPolynomial.C b) = algebraMap k (A j) b :=
        (coord j).commutes b
      have hΓ : ac (coord j (MvPolynomial.C b)) =
          pc (coordinateGraphRing (direction j) (MvPolynomial.C b)) :=
        RingHom.congr_fun (original_common_whole_graph_top_ring A coord rho direction atOrigin j)
          (MvPolynomial.C b)
      have hC : coordinateGraphRing (direction j) (MvPolynomial.C b) = Polynomial.C b :=
        MvPolynomial.aeval_C _ _
      calc
        _ = (F j) (algebraMap (A j) (Localization.Away (d j)) (algebraMap k (A j) b)) :=
          congrArg (F j) (IsScalarTower.algebraMap_apply k (A j) (Localization.Away (d j)) b)
        _ = jl (ac (algebraMap k (A j) b)) :=
          actual_pruned_chart_on_original_chart A coord rho direction atOrigin d j
            (algebraMap k (A j) b)
        _ = jl (ac (coord j (MvPolynomial.C b))) :=
          congrArg (fun z => jl (ac z)) hc.symm
        _ = jl (pc (coordinateGraphRing (direction j) (MvPolynomial.C b))) := congrArg jl hΓ
        _ = jl (pc (Polynomial.C b)) := congrArg (fun z => jl (pc z)) hC
        _ = algebraMap k Loc b := rfl }

theorem actual_pruned_k_algebraMap
    : (let _ : Algebra k Loc := kAlg
       algebraMap k Loc) = (algebraMap G Loc).comp (RingHom.comp pc Polynomial.C) := rfl

theorem actual_pruned_graph_algHom_toRingHom
    (j : Fin n) :
    let _ : Algebra k Loc := kAlg
    (originalPrunedGraphAlgHom A coord rho direction atOrigin d j).toRingHom = F j := rfl

end
end BiranII.OriginalCommonPrunedKAlgebra
