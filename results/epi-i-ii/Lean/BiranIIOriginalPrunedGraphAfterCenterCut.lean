import BiranIIOriginalCommonPrunedChartMaps
import BiranIIOriginalPrunedOriginCoordinateSpan

namespace BiranII.OriginalPrunedGraphAfterCenterCut
open AlgebraicGeometry
open BiranII.PointedEtaleGraphRoster BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalPointedCoordinateRoster BiranII.OriginalPointedCoordinateRosterGamma
open BiranII.OriginalCommonPruningDenominator BiranII.OriginalCommonPrunedChartMaps
open BiranII.OriginalPointedOriginQuotient BiranII.OriginalPointedOriginLocalizedKernel
open BiranII.OriginalPrunedOriginCoordinateSpan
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

private abbrev commonGraphScheme : Scheme.{u} :=
  (originalCommonCoordinateRoster A coord rho direction atOrigin).cover.obj

local notation "S" => commonGraphScheme A coord rho direction atOrigin

def originalPrunedGraphParameterCoeff : Polynomial k →+* Loc :=
  (algebraMap Γ(S, ⊤) Loc).comp (originalCommonParameterCoeff A coord rho direction atOrigin)

local notation "pL" => originalPrunedGraphParameterCoeff A coord rho direction atOrigin d

def originalPrunedGraphClosedParameterIdeal : Ideal Loc :=
  Ideal.span ({pL Polynomial.X} : Set Loc)

local notation "J" => originalPrunedGraphClosedParameterIdeal A coord rho direction atOrigin d

theorem actual_pruned_graph_reads_C
    (j : Fin n) (b : k) :
    (F j) (algebraMap k (Localization.Away (d j)) b) = pL (Polynomial.C b) := by
  let ac := originalCommonChartCoeff A coord rho direction atOrigin j
  let pc := originalCommonParameterCoeff A coord rho direction atOrigin
  let jl := algebraMap Γ(S, ⊤) Loc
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
      congrArg ((F j)) (IsScalarTower.algebraMap_apply k (A j) (Localization.Away (d j)) b)
    _ = jl (ac (algebraMap k (A j) b)) :=
      actual_pruned_chart_on_original_chart A coord rho direction atOrigin d j
        (algebraMap k (A j) b)
    _ = jl (ac (coord j (MvPolynomial.C b))) := congrArg (fun z => jl (ac z)) hc.symm
    _ = jl (pc (coordinateGraphRing (direction j) (MvPolynomial.C b))) := congrArg jl hΓ
    _ = _ := congrArg (fun z => jl (pc z)) hC

theorem actual_pruned_graph_reads_X
    (j : Fin n) (a : Fin 2) :
    (F j) (algebraMap (A j) (Localization.Away (d j)) (coord j (MvPolynomial.X a))) =
      pL (Polynomial.C (direction j a)) * pL Polynomial.X := by
  let ac := originalCommonChartCoeff A coord rho direction atOrigin j
  let pc := originalCommonParameterCoeff A coord rho direction atOrigin
  let jl := algebraMap Γ(S, ⊤) Loc
  calc
    _ = jl (ac (coord j (MvPolynomial.X a))) :=
      actual_pruned_chart_on_original_chart A coord rho direction atOrigin d j
        (coord j (MvPolynomial.X a))
    _ = jl (pc (Polynomial.C (direction j a)) * pc Polynomial.X) :=
      congrArg jl (original_common_chart_scaled_coordinate A coord rho direction atOrigin j a)
    _ = _ := map_mul jl _ _

theorem actual_pruned_graph_closed_cut_eq_named_residue
    (j : Fin n) (hd : rho j (d j) = 1)
    (hk : RingHom.ker (selectedPrunedResidue (rho j) (d j) hd).toRingHom =
      (selectedOriginIdeal (coord j)).map (algebraMap (A j) (Localization.Away (d j)))) :
    (Ideal.Quotient.mk J).comp ((F j)) =
      (((Ideal.Quotient.mk J).comp pL).comp Polynomial.C).comp (selectedPrunedResidue (rho j) (d j) hd).toRingHom := by
  let q : Loc →+* Loc ⧸ J := Ideal.Quotient.mk J
  let g := q.comp ((F j))
  let e : Localization.Away (d j) →ₐ[k] k := selectedPrunedResidue (rho j) (d j) hd
  have hτ : q (pL Polynomial.X) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hspan : RingHom.ker e.toRingHom ≤ RingHom.ker g := by
    change RingHom.ker (selectedPrunedResidue (rho j) (d j) hd).toRingHom ≤ RingHom.ker g
    rw [actual_pruned_origin_ker_eq_coordinate_span (coord j) (rho j) (d j) hd hk]
    apply Ideal.span_le.mpr
    rintro _ ⟨a, rfl⟩
    apply RingHom.mem_ker.mpr
    change q ((F j) (algebraMap (A j) (Localization.Away (d j)) (coord j (MvPolynomial.X a)))) = 0
    rw [actual_pruned_graph_reads_X A coord rho direction atOrigin d j a, map_mul, hτ, mul_zero]
  apply RingHom.ext
  intro z
  let c : Localization.Away (d j) := algebraMap k (Localization.Away (d j)) (e z)
  have he : e c = e z := by
    change e (algebraMap k (Localization.Away (d j)) (e z)) = e z
    simpa only [Algebra.algebraMap_self_apply] using e.commutes (e z)
  have hz : z - c ∈ RingHom.ker e.toRingHom :=
    RingHom.mem_ker.mpr ((map_sub e z c).trans (sub_eq_zero.mpr he.symm))
  have h0 : g (z - c) = 0 := RingHom.mem_ker.mp (hspan hz)
  have hgc : g z = g c := sub_eq_zero.mp ((map_sub g z c).symm.trans h0)
  change q ((F j) z) = q (pL (Polynomial.C (e z)))
  exact hgc.trans (congrArg q (actual_pruned_graph_reads_C A coord rho direction atOrigin d j (e z)))

end
end BiranII.OriginalPrunedGraphAfterCenterCut
