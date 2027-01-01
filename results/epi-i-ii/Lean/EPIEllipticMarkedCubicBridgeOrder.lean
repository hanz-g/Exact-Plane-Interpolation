import EPIEllipticMarkedCubicLeadingDiscriminant

/-! On a chart with reduced bridge u and base parameter u t, divisibility by u detects the exact order of every base series. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve PowerSeries
variable {K : Type*} [Field K]
local notation "P" => PowerSeries K
variable (W : WeierstrassCurve (PowerSeries K))
variable {R : Type*} [CommRing R] [IsDomain R] (φ : PowerSeries K →+* R)
variable {u t : R} (hu : Prime u) (ht : ¬ u ∣ t) (e : φ X = u * t)

omit [IsDomain R] in
include e in
theorem bridge_dvd (u' : ¬ IsUnit u) (z : P) :
    u ∣ φ z ↔ X ∣ z := by
  constructor
  · intro v
    rw [X_dvd_iff]
    by_contra h
    have g := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)
    exact u' (isUnit_of_dvd_unit v (g.map φ))
  · rintro ⟨r,hr⟩
    rw [hr,map_mul,e,mul_assoc]
    exact dvd_mul_right _ _

include hu ht e in
theorem bridge_power (n : ℕ) (z : P) :
    u^n ∣ φ z ↔ X^n ∣ z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨s,hs⟩ := (bridge_dvd φ e hu.not_isUnit z).mp
        ((dvd_pow_self u (Nat.succ_ne_zero n)).trans h)
      rw [hs,map_mul,e,mul_assoc,pow_succ'] at h
      have g := (mul_dvd_mul_iff_left hu.ne_zero).mp h
      have l : u^n ∣ φ s := hu.pow_dvd_of_dvd_mul_left n ht g
      rw [hs,pow_succ']
      exact mul_dvd_mul_left _ ((ih s).mp l)
    · rintro ⟨s,hs⟩
      rw [hs,map_mul,map_pow,e,mul_pow,mul_assoc]
      exact dvd_mul_right _ _

end
end EPI.Elliptic.MarkedCubic
