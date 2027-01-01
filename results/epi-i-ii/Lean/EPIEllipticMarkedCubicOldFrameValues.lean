import EPIEllipticMarkedCubicQuotientSeam

/-! Separate old and bridge frames, including signed exponents. The conic is read on the same two actual conductor charts. -/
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
open Finset
variable (r : ℤ) (μ : Fin 9 → ℤ)

def oldFrame (b : Bool) : K :=
  actualOriginalNativePlaneEndpointValue K e b ^ r /
    ∏ j, actualOriginalNativeFinitePairEndpointValue K e b j ^ μ j

def bridgeFrame (k : ℤ) (b : Bool) : K := bridgeValue e b ^ k

theorem oldFrame_ne (b : Bool) : oldFrame e r μ b ≠ 0 := by
  apply div_ne_zero (zpow_ne_zero r (plane_value_ne e b))
  exact prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero (μ j) (pair_value_ne e b j)

theorem bridgeFrame_ne (k : ℤ) (b : Bool) : bridgeFrame e k b ≠ 0 :=
  zpow_ne_zero k (bridge_value_ne e b)

theorem frame_values (k : ℤ) :
    oldFrame e r μ true = 1 ∧ bridgeFrame e k false = 2 ^ k ∧ bridgeFrame e k true = 1 := by
  simp [oldFrame,bridgeFrame,(bridge_values e).1,(bridge_values e).2,
    (actual_original_native_plane_endpoint_values K e).2,
    fun j => (actual_original_native_finite_pair_endpoint_values K e j).2]

theorem combine_exponents {x : K} (h : x ≠ 0) (s : Finset (Fin 9)) :
    ∏ i ∈ s, x ^ μ i = x ^ (∑ i ∈ s, μ i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi,sum_insert hi,ih,zpow_add₀ h]

end
end EPI.Elliptic.MarkedCubic
