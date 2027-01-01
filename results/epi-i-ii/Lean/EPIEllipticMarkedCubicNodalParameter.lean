import EPIEllipticMarkedCubicMarkedValues
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.NonsingularStratum
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.KernelStratum
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.JInvariant

/-! On the whole unit circle the parameter on the nodal cubic recovers the analytic parameter modulo q. This estimate also applies to points tending to the origin. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open TauCeti WeierstrassCurve
variable {F : Type*} [NormedField F] [CompleteSpace F] [IsUltrametricDist F]
    {q p v : Fˣ} (hq : ‖(q:F)‖ < 1) {x y : F}

include hq in
theorem nodal_error (u : Fˣ) (hu : ‖(u:F)‖ = 1) (hn : u ≠ 1) :
    ‖tateUniformizationY q u - (u:F) *
      (tateUniformizationX q u + tateUniformizationY q u)‖ ≤ ‖(q:F)‖ := by
  have ha : 1 - (u:F) ≠ 0 := sub_ne_zero.mpr (fun z => hn (Units.ext z.symm))
  have h₁ := norm_tateUniformizationX_sub_le_of_norm_eq_one q u hq hu
  have h₂ := norm_tateUniformizationY_sub_le_of_norm_eq_one q u hq hu
  have h₃ : ‖1 - (u:F)‖ ≤ 1 := by
    simpa only [hu,norm_one,max_self] using IsUltrametricDist.norm_sub_le_max (1:F) u
  have he : (1 - (u:F)) * ((u:F)^2/(1-u)^3) = u * ((u:F)/(1-u)^2) := by
    field_simp
  have e : tateUniformizationY q u - (u:F) *
      (tateUniformizationX q u + tateUniformizationY q u) =
      (1 - (u:F)) * (tateUniformizationY q u - (u:F)^2/(1-u)^3) -
      u * (tateUniformizationX q u - (u:F)/(1-u)^2) := by
    rw [mul_sub,he,mul_sub (u:F)]
    ring
  rw [e]
  refine (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h₃).trans h₂
  · rwa [norm_mul,hu,one_mul]

end
end EPI.Elliptic.MarkedCubic
