import EPIEllipticMarkedCubicNormalizeAtContacts

/-! The inverse change of equation transports affine points. In the case fixing the origin, first-order vectors transform by its linear part. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
  (c : VariableChange R) (Z X Y : R)
variable (g : Axes R)
variable {S : Type*} [CommRing S] (φ : R →+* S)
variable (s : VariableChange R)

theorem on_changed_affine (h : W.toAffine.Equation X Y) :
    (c • W).toAffine.Equation (xChange c⁻¹ 1 X) (yChange c⁻¹ 1 X Y) := by
  rw [affine_iff,change_iff,inv_smul_smul,← affine_iff]
  exact h

theorem tangent_affine (h : W.toAffine.Equation (Z*X) (Z*Y)) (r : c.r = 0) (t : c.t = 0) :
    (c • W).toAffine.Equation (Z*xChange c⁻¹ 0 X) (Z*yChange c⁻¹ 0 X Y) := by
  have e := on_changed_affine W c _ _ h
  have l : (c⁻¹).r = 0 := by rw [VariableChange.inv_def];simp [r]
  have m : (c⁻¹).t = 0 := by rw [VariableChange.inv_def];simp [r,t]
  have u : xChange c⁻¹ 1 (Z*X) = Z*xChange c⁻¹ 0 X := by unfold xChange;rw [l];ring
  have v : yChange c⁻¹ 1 (Z*X) (Z*Y) = Z*yChange c⁻¹ 0 X Y := by unfold yChange;rw [m];ring
  rwa [u,v] at e

end
end EPI.Elliptic.MarkedCubic
