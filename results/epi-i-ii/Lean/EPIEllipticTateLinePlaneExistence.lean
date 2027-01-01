import EPIEllipticTateLinePlaneCoordinates

/-! Actual solutions on the Tate curve, with theta rather than a free coefficient array as the common denominator. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K] [CharZero K] {p : Kˣ}
open PowerSeries
open scoped Pointwise

omit [CharZero K] in
theorem plane_coordinates (hq : ‖(q:K)‖ < 1) : Nonempty (PlaneCoordinates q hq) := by
  obtain ⟨f,v⟩ := theta_square hq
  obtain ⟨z,k⟩ := raise_coordinate hq f
  have l (u : Kˣ) : value hq (by decide) u z = tateTheta q u ^ 3 := by
    rw [k,v,pow_succ (tateTheta q u) 2]
  obtain ⟨g,h,j⟩ := exists_hasSum_tateTheta_sq_mul_tateUniformizationX q hq
  obtain ⟨x,w⟩ := raise_coordinate hq ⟨g,h⟩
  obtain ⟨r,m,n⟩ := exists_hasSum_tateTheta_pow_three_mul_tateUniformizationY q hq
  let a := divisorSumAt 1 (q : K)
  refine ⟨⟨z,x - (2*a) • z,⟨r,m⟩ + a • z,l,?_,?_⟩⟩
  · intro u b
    have y : value hq (by decide) u (⟨g,h⟩ : Space q 1 2) =
        tateTheta q u ^ 2 * (tateUniformizationX q u + 2*a) := by
      apply (series hq _ _ _).unique
      simpa only [Units.val_zpow_eq_zpow_val] using j u b
    rw [map_sub,_root_.map_smul,smul_eq_mul,l,w,y]
    ring
  · intro u b
    have y : value hq (by decide) u (⟨r,m⟩ : Space q (-1) 3) =
        tateTheta q u ^ 3 * (tateUniformizationY q u - a) := by
      apply (series hq _ _ _).unique
      simpa only [Units.val_zpow_eq_zpow_val] using n u b
    rw [map_add,_root_.map_smul,smul_eq_mul,l,y]
    ring

end
end EPI.Elliptic.TateLine
