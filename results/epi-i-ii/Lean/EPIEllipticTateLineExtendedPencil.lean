import EPIEllipticTateLineMarkedMultiplicity

/-! Divide a theta section vanishing at any given point, then extend coefficients and expand at the independent crossing. -/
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
local notation "Rₛ" => PowerSeries S


theorem residual_germ (hd : 0 < d) (u p : Kˣ) (f : Space q c (d+1))
    (w : value hq (by omega) u f = 0) :
    ∃ y ∈ whole S q p (c / (-u⁻¹)) d,
      overGerm S hq (by omega) p f = overGerm S hq (by decide) p (single q (-u⁻¹))*y := by
  let b := c/(-u⁻¹)
  have t : ∀ g : Space q (b * -u⁻¹) (d+1), value hq (by omega) u g = 0 →
      ∃ y ∈ whole S q p b d,
        overGerm S hq (by omega) p g = overGerm S hq (by decide) p (single q (-u⁻¹))*y := by
    intro g z
    obtain ⟨k,e,_⟩ := (divide hq hd b u g).mp z
    exact ⟨_,over_mem S hd p k,by rw [← e,over_mul S hd (by decide),mul_comm]⟩
  rw [show b * -u⁻¹ = c from div_mul_cancel _ _] at t
  exact t f w

theorem residual_generator (hd : 0 < d) (u p c : Kˣ) :
    ∃ t : Rₛ, ∀ f : Space q c (d+1), ∃ y ∈ whole S q p (c / (-u⁻¹)) d,
      overGerm S hq (by omega) p f = atValue S hq (by omega) u f • t +
        overGerm S hq (by decide) p (single q (-u⁻¹))*y := by
  let _ := infinite_point hq
  obtain ⟨g,z⟩ := nonvanishing hq (d:=d+1) c u (by omega)
  let E := value (d:=d+1) (c:=c) hq (by omega) u
  let v := (E g)⁻¹ • g
  have j : E v = 1 := by unfold v;rw [_root_.map_smul,smul_eq_mul,inv_mul_cancel₀ z]
  refine ⟨overGerm S hq (by omega) p v,fun f => ?_⟩
  have l : E (f - E f • v) = 0 := by rw [map_sub,_root_.map_smul,j,smul_eq_mul,mul_one,sub_self]
  obtain ⟨y,t,k⟩ := residual_germ S hd u p _ l
  have h : overGerm S hq (by omega) p (f - E f • v) =
      overGerm S hq (by omega) p f - overGerm S hq (by omega) p (E f • v) := by
    simp only [overGerm,map_sub]
  rw [h,over_smul] at k
  exact ⟨y,t,by rw [add_comm (_ • _)];exact sub_eq_iff_eq_add.mp k⟩

end
end EPI.Elliptic.TateLine
