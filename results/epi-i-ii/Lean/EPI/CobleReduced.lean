import EPI.CobleDigits
import EPI.JetRank

/-! Any nonzero determinant of a square specialization over a quotient of the quadratic valuation ring persists at every realized node tuple. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

open EPIShared.ActualAtSitesMatrix

variable {K L R S : Type*} [Field K] [Field L] [CommRing R] [CommRing S]

theorem sites_map (x : Point K) (e : K →+* L) : sends e (site x) (site (e ∘ x)) :=
  fun i => by simp only [site,map_div₀,point_map,and_self]

theorem sites_real : sends realize integralSite (site localPoint) := by
  apply sends_of_valid
  intro i
  have h : pointOn localPoint i 0 ≠ 0 := by
    have a := ((unit i).map realize).ne_zero
    rwa [point_map] at a
  exact ⟨div_mul_cancel₀ _ h,div_mul_cancel₀ _ h⟩

theorem reduced_ne {T : Type*} [CommRing T] (p : O →+* T)
    (e : FieldOfDefinition →+* K) {y : T} {z : O} {b : FieldOfDefinition} {c : K}
    (m : p z = y) (r : realize z = loc b) (u : e b = c) (t : y ≠ 0) : c ≠ 0 := by
  rw [← u,map_ne_zero_iff e e.injective,← map_ne_zero_iff loc loc.injective,
    ← r,map_ne_zero_iff _ realize_injective]
  exact fun h => t (m.symm.trans (by rw [h,map_zero]))

end
end EPI.Incidence.Coble
