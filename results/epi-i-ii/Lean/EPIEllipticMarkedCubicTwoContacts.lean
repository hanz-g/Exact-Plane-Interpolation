import EPIEllipticMarkedCubicBridgeTangentCone

/-! If the opposite tangent factors are nonzero at the two contacts, the discriminant has order exactly two. No classification of singular fibers is invoked. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve PowerSeries
variable {K : Type*} [Field K]
variable (W : WeierstrassCurve (PowerSeries K))
variable {R : Type*} [CommRing R] [IsDomain R] (φ : PowerSeries K →+* R)
variable {u t : R} (hu : Prime u) (ht : ¬ u ∣ t) (e : φ X = u * t)
variable (x y : R)
  (eq : (W.map φ).toAffine.Equation (u*x) (u*y))

include hu ht e eq in
theorem order_two_of_contacts (h : AtNode W)
    (p : ∀ z : R, ¬ u ∣ y+t*z) (q : ∀ z : R, ¬ u ∣ y+x+t*z) :
    OrderTwo W.Δ := by
  obtain ⟨_,_,⟨a,ha⟩,⟨b,hb⟩,_⟩ := AtNode.vanishing W h
  obtain ⟨d,hd⟩ := bridge_constant W φ hu ht e x y eq ha hb
  obtain ⟨r,l,c⟩ := leading_delta W h a b d ha hb hd
  have k := bridge_cone W φ hu e x y eq h a b d ha hb hd
  have ne : constantCoeff r ≠ 0 := by
    intro z
    have v : u ∣ φ (b^2+a*b-d) := by
      apply (bridge_dvd φ e hu.not_isUnit _).mpr
      rw [X_dvd_iff,map_sub,map_add,map_pow,map_mul,← c,z]
    have w := (dvd_add_left (dvd_mul_of_dvd_right v (t^2))).mp k
    rcases hu.dvd_or_dvd w with g|g
    · apply p (-φ b)
      rwa [mul_neg,← sub_eq_add_neg]
    · exact q _ g
  have m := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ne)
  exact ⟨m.unit,l⟩

end
end EPI.Elliptic.MarkedCubic
