import EPIEllipticTateLineLowerJet

/-! A degree-one section with two vanishing coefficients is zero. Multiply by a block avoiding just one orbit and divide by the canonical block at the mark. This avoids any choice of a lift of the multiplier. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K] [CharZero K] {p : Kˣ}
open PowerSeries
open scoped Pointwise

include hq

theorem one_jet (f : Space q c 1) (z : X^2 ∣ taylor 2 p f.val) : f = 0 := by
  classical
  let _ := infinite_point hq
  obtain ⟨b,hb⟩ := avoid (q:=q) {cl q (-p⁻¹) * cl q (-p⁻¹) / cl q c}
  rw [Finset.mem_singleton] at hb
  let v := -b⁻¹
  have e : -v⁻¹ = b := by simp [v]
  let w := c * (-v⁻¹) / (-p⁻¹)
  have a : cl q w ≠ cl q (-p⁻¹) := by
    intro h
    unfold w at h
    rw [e,map_div,map_mul] at h
    apply hb
    calc
      _ = (cl q c * cl q b / cl q (-p⁻¹)) * cl q (-p⁻¹) / cl q c := by
        rw [div_mul_cancel, _root_.mul_comm (cl q c) (cl q b), _root_.mul_div_cancel_right]
      _ = _ := by rw [h]
  have d : ∀ y : Space q (w * -p⁻¹) (1+1), X^(1+1) ∣ taylor 2 p y.val → y = 0 := by
    intro y l
    obtain ⟨t,j,r⟩ := lower_jet hq (by decide : 0 < 1) y l
    have k : t = 0 := by
      apply one_injective hq w p a
      rw [map_zero,← constant_taylor _ _ _ _ 2,← X_dvd_iff]
      rwa [pow_one] at j
    rw [← r,k,map_zero]
  rw [show w * -p⁻¹ = c * -v⁻¹ from div_mul_cancel _ _] at d
  apply times_injective hq (by decide) (separates hq (by decide) c) v
  rw [map_zero]
  apply d
  change X^(1+1) ∣ taylor 2 p (product f (single q (-v⁻¹))).val
  rw [taylor_product (hq:=hq) (by decide) (by decide)]
  exact dvd_mul_of_dvd_left z _

end
end EPI.Elliptic.TateLine
