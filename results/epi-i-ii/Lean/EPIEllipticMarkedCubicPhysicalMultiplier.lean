import EPIEllipticMarkedCubicOldFrameValues

/-! Gluing formula from the two actual longitudinal frames. All degrees and all nine exceptional exponents are signed. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.CobleOppositeRuling
open scoped Matrix
variable {K : Type*} [Field K]
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Coble.FirstNormalNativeConductor
open EPI.Incidence.Coble.FirstNormalNativeLine EPI.Incidence.Coble.ProjCoordinates
open EPI.Elliptic
variable (e : Fld →+* K)
open Finset
variable (r : ℤ) (μ : Fin 9 → ℤ)

theorem frame_multiplier {k : ℤ} (h : k = 3*r - ∑ i, μ i) :
    (oldFrame e r μ false / oldFrame e r μ true) /
        (bridgeFrame e k false / bridgeFrame e k true) =
      actualOriginalNativePeriodValue K e ^ r *
        ∏ i, actualOriginalNativeNodeWeightValue K e i ^ μ i := by
  obtain ⟨s,t,u⟩ := frame_values e r μ k
  rw [s,t,u,div_one,div_one,h,zpow_sub₀ (two_ne e),zpow_mul]
  have two : (2:K)^(3:ℤ) = 8 := by norm_num
  rw [two,actualOriginalNativePeriodValue,(actual_original_native_plane_endpoint_values K e).2,
    mul_one,div_zpow]
  simp_rw [actualOriginalNativeNodeWeightValue,fun j =>
    (actual_original_native_finite_pair_endpoint_values K e j).2,mul_one,div_zpow]
  rw [prod_div_distrib,combine_exponents μ (two_ne e),oldFrame]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem root_ratio {a b : Bool → K} {k : ℤ}
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (h : CompatibleEnds a b (oldFrame e r μ) (bridgeFrame e k))
    (hk : k = 3*r - ∑ i, μ i) :
    rootPoint b / rootPoint a = actualOriginalNativePeriodValue K e ^ r *
      ∏ i, actualOriginalNativeNodeWeightValue K e i ^ μ i :=
  (h.quotient ha hb (oldFrame_ne e r μ) (bridgeFrame_ne e k)).trans
    (frame_multiplier e r μ hk)

end
end EPI.Elliptic.MarkedCubic
