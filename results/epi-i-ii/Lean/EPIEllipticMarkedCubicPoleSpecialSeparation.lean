import EPIEllipticMarkedCubicTransportOldValues
import EPIEllipticBinaryMarkedPeriod

/-! The signed pole comparison separates the crossing from the origin on the old component. Their generic separation does not need to be assumed. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.CobleOppositeRuling
open scoped Matrix
variable {K : Type*} [Field K]
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Coble.FirstNormalNativeConductor
open EPI.Elliptic
variable (e : Fld →+* K)
open FastCurve EPI.Mixed
open Finset
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Normal
variable {a b : Bool → K}
variable {R : Type*} [CommRing R] {u x y : R} (p : OldJets (K:=K) u x y)

theorem actual_period_not_torsion (d : ℤ) (h : d ≠ 0) :
    actualOriginalNativePeriodValue K e ^ d ≠ 1 := by
  rw [actual_original_native_period_value,← map_zpow₀]
  intro t
  exact Binary.w_order d h (e.injective (t.trans (map_one e).symm))

theorem OldJets.pole_separated {q : BinaryForm K 1} {z : K}
    (j : linearValue q z 1 = 0)
    (h : Matches e (canonical-fast) (endTerm p.X) (endpoint q)) :
    z ≠ 0 ∧ z ≠ p.origin ∧ value p.X z 1 ≠ 0 := by
  have r (i : Bool) := (h.nonzero i).mp (p.horizontal i)
  have t := pole_ratio e p.horizontal r h
  have c := root_of_linear j (r true)
  rw [← c,p.own_root] at t
  have a : z ≠ 0 := c.symm ▸ root_nonzero r
  have b : z ≠ p.origin := by
    intro k
    rw [k,div_self p.unit] at t
    exact actual_period_not_torsion e _ (by decide) t.symm
  exact ⟨a,b,by simp [p.zeros,a,b]⟩

end
end EPI.Elliptic.MarkedCubic
