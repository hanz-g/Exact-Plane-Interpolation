import EPI.NormalCokernel
import EPILinearEquivCokernelOfSquare

namespace EPI.Incidence.Coble.Normal
open BiranII EPIShared.ActualAtSitesMatrix EPILinearEquivCokernelOfSquare
open Finset Matrix Marked
noncomputable section
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]

/-- Exact packing of the same marked jet cokernel, not a dimension comparison. -/
def actualNormalPackedJetCokernelEquiv (v : Ten → K × K) (a : Div) :
    (BiranII.Targets K (ordersOf a) ⧸ LinearMap.range
      (BiranII.atSites (ordersOf a) v (a.1.toNat + 1))) ≃ₗ[K] Coker v a :=
  linearCokernelEquivOfSquare (BiranII.atSites (ordersOf a) v (a.1.toNat + 1))
    (matrix v a).mulVecLin (packSource K (a.1.toNat + 1))
    (packTarget K (ordersOf a)) (fun c => by
      change packTarget K (ordersOf a) (BiranII.atSites (ordersOf a) v (a.1.toNat + 1) c) =
        (Torsion.jetMatrix v (ordersOf a) (a.1.toNat + 1)).mulVec (packSource K (a.1.toNat + 1) c)
      exact (Torsion.jet_apply (ordersOf a) v (a.1.toNat + 1) c).symm)

theorem actual_normal_packed_jet_cokernel_generator (v : Ten → K × K) (a : Div)
    (z : BiranII.Targets K (ordersOf a)) :
    actualNormalPackedJetCokernelEquiv K v a
      ((LinearMap.range (BiranII.atSites (ordersOf a) v (a.1.toNat + 1))).mkQ z) =
      (LinearMap.range (matrix v a).mulVecLin).mkQ (packTarget K (ordersOf a) z) := by
  rfl

/-- The class of the genuinely given local polynomial jets is the old
    marked obstruction under the actual packed quotient equivalence. -/
theorem actual_normal_obstruction_packed_jet_value (v : Ten → K × K) (a : Div)
    (u : LocalData K) :
    actualNormalPackedJetCokernelEquiv K v a
      ((LinearMap.range (BiranII.atSites (ordersOf a) v (a.1.toNat + 1))).mkQ
        ((packTarget K (ordersOf a)).symm (localJets v a u))) =
      obstruction v a u := by
  simpa only [LinearEquiv.apply_symm_apply, obstruction, LinearMap.comp_apply] using
    actual_normal_packed_jet_cokernel_generator K v a
      ((packTarget K (ordersOf a)).symm (localJets v a u))

end
end EPI.Incidence.Coble.Normal
