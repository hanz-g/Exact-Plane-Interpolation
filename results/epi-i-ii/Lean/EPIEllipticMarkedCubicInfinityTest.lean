import EPIEllipticMarkedCubicCrossingOnPoleChart
import EPIEllipticMarkedCubicGeometricMark

/-! If the marked section specializes to infinity, the tangent quotient forces exactly the old origin. This also detects nonzero affine denominators from the old coordinate. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open PowerSeries
open EPI.CobleOppositeRuling
variable {K : Type*} [Field K]
variable {R : Type*} [CommRing R] {δ : Fin 6 → PowerSeries K}
  {b : RawContacts δ R} (p : OldRuling b)
variable {Z U V : PowerSeries K} {z : K}

theorem at_zero_denominator {A : Type*} [CommRing A] [IsDomain A]
    {c : Fin 6 → A} {u v : A} (k : c 5 ≠ 0) (h : raw c 0 u v = 0) : u = 0 := by
  simpa [raw,k] using h

theorem OldRuling.infinity_test (l : IsUnit (δ 5)) (a : z ≠ 0)
    (h : raw δ Z U V = 0) (k : p.Specializes z Z U V) (t : constantCoeff Z = 0) :
    constantCoeff U = 0 ∧ constantCoeff V ≠ 0 ∧ z = p.origin := by
  have e := congrArg constantCoeff h
  rw [map_raw,t,map_zero] at e
  have m : constantCoeff U = 0 :=
    at_zero_denominator (c:=constantCoeff ∘ δ) (l.map constantCoeff).ne_zero e
  have y := p.tangent_label a k
  simp only [RawContacts.TangentLabel,RawContacts.linearForm,map_sub,map_mul,
    t,m,mul_zero,sub_zero] at y
  obtain ⟨r,s⟩ := y
  have d : z / p.origin = 1 :=
    mul_right_cancel₀ r (s.symm.trans (one_mul _).symm)
  exact ⟨m,r,(div_eq_one_iff_eq p.unit).mp d⟩

end
end EPI.Elliptic.MarkedCubic
