import EPIEllipticTateLinePlaneAbscissa

/-! The abscissa vanishes at the flex but cannot vanish to second order there. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K] [CharZero K] {p : Kˣ}
open PowerSeries
open scoped Pointwise
variable {hq} (r : PlaneCoordinates q hq)
open EPI.Elliptic.MarkedChart


theorem PlaneCoordinates.x_order :
    AtOrder 1 (readTheta hq 1 _ (by decide) r.x) := by
  have a := r.z_order
  apply order_of_dvd
  · rw [pow_one,X_dvd_iff]
    have z := X_dvd_iff.mp (a.positive (by decide))
    have b := r.equation_jet 1
    dsimp only at b
    have j := congrArg constantCoeff b
    simp only [map_mul,map_add,map_pow,z,mul_zero,zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0),add_zero] at j
    exact eq_zero_of_pow_eq_zero j.symm
  intro h
  classical
  let _ := infinite_point hq
  obtain ⟨u,b⟩ := avoid (q:=q) {1}
  rw [Finset.mem_singleton] at b
  have hu : u ∉ Subgroup.zpowers q := mt (QuotientGroup.eq_one_iff _).mpr b
  have hc : cl q u ≠ cl q 1 := by rwa [map_one]
  have f := flex_unique (hq:=hq) hc
  rw [inv_one,neg_mul_neg,one_mul,one_mul] at f
  let v := tateUniformizationX q u
  apply r.x_ne v
  apply sub_eq_zero.mp
  apply f
  · rw [map_sub,_root_.map_smul,PowerSeries.smul_eq_C_mul]
    exact dvd_sub h (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by decide : 2 ≤ 3)).trans a.dvd) _)
  rw [map_sub,_root_.map_smul,smul_eq_mul,r.base,r.xval _ hu,mul_comm v,sub_self]

end
end EPI.Elliptic.TateLine
