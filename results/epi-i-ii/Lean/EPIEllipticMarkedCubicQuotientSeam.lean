import EPIEllipticMarkedCubicFrameTransport
import EPIPaperIActualOriginalNativeSignedEndpointScalar
import EPI.BridgeTrace

/-! The two values of the quotient coordinate on the very same original conductor overlaps as the plane generators. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.CobleOppositeRuling
open scoped Matrix
variable {K : Type*} [Field K]
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Coble.FirstNormalNativeConductor
open EPI.Incidence.Coble.FirstNormalNativeLine EPI.Incidence.Coble.ProjCoordinates
open EPI.Elliptic
variable (e : Fld →+* K)

def bridgeValue (b : Bool) : K :=
  actualOriginalPairZeroEndpointEval K e b
    (originalFrontConductorOverlapDehom K e (actualOriginalPairZeroEndpointAxis b) (Bridge.conic K))

theorem bridge_values : bridgeValue e false = 2 ∧ bridgeValue e true = 1 := by
  unfold bridgeValue
  rw [actual_original_pair_zero_endpoint_dehom_eval,actual_original_pair_zero_endpoint_dehom_eval]
  change Bridge.atPair 0 1 (Bridge.conic K) = 2 ∧ Bridge.atPair 1 0 (Bridge.conic K) = 1
  simp [Bridge.conic_value]

theorem plane_value_ne (b : Bool) : actualOriginalNativePlaneEndpointValue K e b ≠ 0 := by
  obtain ⟨u,v⟩ := actual_original_native_plane_endpoint_values K e
  cases b
  · rw [u];exact (opens e).base
  · rw [v];exact one_ne_zero

theorem pair_value_ne (b : Bool) (i : Fin 9) : actualOriginalNativeFinitePairEndpointValue K e b i ≠ 0 := by
  obtain ⟨u,v⟩ := actual_original_native_finite_pair_endpoint_values K e i
  cases b
  · rw [u]
    exact mul_ne_zero ((opens e).nonzero _) ((opens e).nonzero _)
  · rw [v];exact one_ne_zero

include e in
theorem two_ne : (2:K) ≠ 0 := by
  simpa only [map_ofNat] using ((map_ne_zero e).mpr (by norm_num : (2:Fld) ≠ 0))

theorem bridge_value_ne (b : Bool) : bridgeValue e b ≠ 0 := by
  cases b
  · rw [(bridge_values e).1]
    exact two_ne e
  · rw [(bridge_values e).2]
    exact one_ne_zero

end
end EPI.Elliptic.MarkedCubic
