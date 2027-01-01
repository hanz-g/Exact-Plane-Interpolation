import BiranIINativeSelectedWeightedDerivedJetCokernel
import BiranIIFullRosterJetCokernel
import EPIPaperIActualNormalPackedJetCokernel

/-! Actual selected weighted H¹ on the specified marked scheme and
    module, with the same ground arrows, plane isomorphism, mark arrows,
    and actual readbacks.  The old ordered normal jet obstruction class
    is obtained by the exact native jet cokernel and packing maps; no
    geometric transverse disk or choice of η is assumed. -/
namespace EPI.Incidence.Coble.Normal
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeWeightedSelectedGeometryCertificate BiranII.NativeSelectedWeightedDerivedJetCokernel
open BiranII.FullRosterJetCokernel BiranII.OriginalTauFirstPlaneLabels BiranII
open EPIOneMarkedRees EPI.PolynomialJet
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIShared.ActualAtSitesMatrix
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u

theorem actual_selected_marked_normal_HOne_cokernel
    (K : Type u) [Field K] (a : Div) {B E : Scheme.{u}}
    (rB : B ⟶ Spec (CommRingCat.of K)) (rE : E ⟶ Spec (CommRingCat.of K))
    (pB : B ⟶ E) (M : B.Modules)
    (w : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) K)) [IsIso w]
    (hGround : w ≫ Proj.toSpecCoeff (R := K)
      (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) K) = rE)
    (m : Ten → (Spec (CommRingCat.of K) ⟶ E)) (v : Ten → K × K)
    (hc : ∀ i, IsClosedImmersion (m i))
    (hm : ∀ i, m i ≫ (w ≫ (tauFirstPlaneIso K).hom) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate (v i)))) ≫
        xZeroParameterization K)
    (I : E.IdealSheafData)
    (hGeom : NativeWeightedSelectedGeometry rB rE pB M
      ((Scheme.Modules.pullback w).obj (Proj.twistingSheaf
        (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) K) (a.1.toNat : ℤ)))
      I (Finset.univ : Finset Ten) (fun i => (m i).ker) (ordersOf a)) :
    let _ : B.Over (Spec (CommRingCat.of K)) := ⟨rB⟩
    ∃ (eJ : Cohomology M 1 ≃ₗ[K]
          (BiranII.Targets K (ordersOf a) ⧸ LinearMap.range
            (BiranII.atSites (ordersOf a) v (a.1.toNat + 1))))
      (eN : Cohomology M 1 ≃ₗ[K] Coker v a),
      eN = eJ.trans (actualNormalPackedJetCokernelEquiv K v a) ∧
      ∀ u₀ : LocalData K, eN (eJ.symm
        ((LinearMap.range (BiranII.atSites (ordersOf a) v (a.1.toNat + 1))).mkQ
          ((packTarget K (ordersOf a)).symm (localJets v a u₀)))) =
        obstruction v a u₀ := by
  intro bOver
  let _ : B.Over (Spec (CommRingCat.of K)) := bOver
  obtain ⟨eH⟩ := actual_native_selected_weighted_derived_jet_cokernel K a.1.toNat
    rB rE pB M w hGround (Finset.univ : Finset Ten) m v (ordersOf a) hc hm I hGeom
  obtain ⟨eR⟩ := actual_full_roster_jet_cokernel K (ordersOf a) v (a.1.toNat + 1)
  let eJ := eH.trans eR
  refine ⟨eJ, eJ.trans (actualNormalPackedJetCokernelEquiv K v a), rfl, ?_⟩
  intro u₀
  simpa only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using
    actual_normal_obstruction_packed_jet_value K v a u₀

end
end EPI.Incidence.Coble.Normal
