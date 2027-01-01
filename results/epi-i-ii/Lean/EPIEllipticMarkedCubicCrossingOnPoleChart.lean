import EPIEllipticMarkedCubicPoleSpecialSeparation
import EPIEllipticMarkedCubicRawTransport
import EPIEllipticMarkedCubicGeometricMark

/-! A nonzero centered horizontal value forces the affine coordinate to be a unit on the whole trait. This detects separation from the point at infinity before passing to the generic field. -/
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
open PowerSeries
variable {δ : Fin 6 → PowerSeries K} {Z U V : PowerSeries K}

theorem denominator_unit (l : IsUnit (δ 5)) (h : raw δ Z U V = 0)
    (r : PowerSeries K) (d : constantCoeff (U-r*Z) ≠ 0) : IsUnit Z := by
  apply isUnit_iff_constantCoeff.mpr
  apply isUnit_iff_ne_zero.mpr
  intro k
  have a := congrArg constantCoeff h
  rw [map_raw,map_zero] at a
  have b : constantCoeff (δ 5) ≠ 0 := (l.map constantCoeff).ne_zero
  rw [map_sub,map_mul,k,mul_zero,sub_zero] at d
  have n := mul_ne_zero b (pow_ne_zero 3 d)
  simp [raw,k,n] at a

variable {p} (c : p.Chart δ)

theorem OldJets.Chart.pole_affine (l : IsUnit (δ 5))
    {q : BinaryForm K 1} {z : K} (j : linearValue q z 1 = 0)
    (h : Matches e (canonical-fast) (endTerm p.X) (endpoint q))
    (k : raw δ Z U V = 0) (a : c.ruling.Specializes z Z U V) :
    z ≠ p.origin ∧ IsUnit Z := by
  obtain ⟨_,n,r⟩ := p.pole_separated e j h
  obtain ⟨d,d₀,v,_⟩ := a
  refine ⟨n,denominator_unit l k c.contacts.r ?_⟩
  rw [v]
  exact mul_ne_zero d₀ r

end
end EPI.Elliptic.MarkedCubic
