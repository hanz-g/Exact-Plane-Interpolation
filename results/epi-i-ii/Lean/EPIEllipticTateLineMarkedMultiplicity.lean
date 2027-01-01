import EPIEllipticTateLineExtendedGerm

/-! An arbitrary lift of a point gives either a simple zero or a unit. The order depends only on the class, including at the period translates. -/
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
variable (S : Type*) [Field S] [Algebra K S]


theorem point_order (p u : Kˣ) (i : ℕ) (hi : i ≤ 1)
    (w : i = 1 ↔ cl q p = cl q u) :
    AtOrder i (overGerm S hq (by decide) p (single q (-u⁻¹))) := by
  apply AtOrder.rebase _ hi _ (by simp) (by simp)
  let f := single q (-u⁻¹)
  have j : constantCoeff (readTheta hq p _ (by decide) f) = 0 ↔ cl q p = cl q u := by
    change constantCoeff (taylor 2 p f.val) = 0 ↔ _
    rw [constant_taylor hq (by decide),block_zero]
  interval_cases i
  · rw [MarkedChart.order_zero,isUnit_iff_constantCoeff]
    exact isUnit_iff_ne_zero.mpr (mt j.mp (mt w.mpr (by decide)))
  apply order_of_dvd
  · rw [pow_one,X_dvd_iff]
    exact j.mpr (w.mp rfl)
  intro v
  have h := one_jet hq (p:=p) f v
  classical
  let _ := infinite_point hq
  obtain ⟨a,k⟩ := avoid (q:=q) {cl q u}
  exact k (Finset.mem_singleton.mpr ((block_zero hq u a).mp
    (show value hq (by decide) a f = 0 from by rw [h,map_zero])))

end
end EPI.Elliptic.TateLine
