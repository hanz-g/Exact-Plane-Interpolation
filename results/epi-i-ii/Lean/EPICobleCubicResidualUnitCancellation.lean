import EPIActualRegularPrincipalPullbackAffine

/-! The single algebraic cancellation used by the cubic through the
other nine marks: on the normalized curve the residual obtained after
removing its original exceptional factor is a unit, not just nonzero. -/
namespace EPI.CobleCubicResidualUnitCancellation
universe u v

theorem residual_isUnit_of_same_principal_curve_factor
    {B : Type u} {S : Type v} [CommRing B] [CommRing S]
    (φ : B →+* S) (r h c : B) (P Q A k : S) (ρ : Sˣ)
    (hc : c = r*h) (hr : φ r = (ρ : S)*P)
    (hP : IsRegular P) (hk : IsUnit k)
    (hnum : Q * A^3 * φ c = k * P) : IsUnit (φ h) := by
  have hc' : φ c = ((ρ : S)*P) * φ h := by rw [hc,map_mul,hr]
  have hh : P * (((Q * A^3) * (ρ : S)) * φ h) = P * k :=
    (show P * (((Q * A^3) * (ρ : S)) * φ h) =
          (Q * A^3) * (((ρ : S) * P) * φ h) by ac_rfl).trans
      ((congrArg (fun x : S => (Q*A^3)*x) hc'.symm).trans
        (hnum.trans (mul_comm k P)))
  have he : (((Q * A^3) * (ρ : S)) * φ h) = k := hP.left hh
  exact isUnit_of_mul_isUnit_right (Eq.mpr (congrArg IsUnit he) hk)

theorem residual_avoids_same_curve_point
    {B : Type u} {S : Type v} [CommRing B] [CommRing S]
    (φ : B →+* S) (q : Ideal S) [q.IsPrime]
    {h : B} (hu : IsUnit (φ h)) : h ∉ q.comap φ := by
  exact fun hm => q.notMem_of_isUnit hu hm

end EPI.CobleCubicResidualUnitCancellation
