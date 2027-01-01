import EPIEllipticMarkedCubicBridgeDegrees

/-! A pointwise gluing criterion in terms of the original divisor. The intersection degree and the finite labelling are computed, including for M minus P. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.CobleOppositeRuling
open scoped Matrix
variable {K : Type*} [Field K]
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Coble.FirstNormalNativeConductor
open EPI.Elliptic
variable (e : Fld →+* K)
open FastCurve EPI.Mixed
open Finset
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Normal
variable {a b : Bool → K}

def Matches (D : Coble.Div) (a b : Bool → K) : Prop :=
  CompatibleEnds a b (oldFrame e (oldClass D).1 (fun i => (oldClass D).2 (indexOf i)))
    (bridgeFrame e (Kdot D))

theorem ratio_of_old (D : Coble.Div) (u : (oldClass D).2 0 = 0)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) (t : Matches e D a b) :
    rootPoint b / rootPoint a = actualOriginalNativePeriodValue K e ^ (oldClass D).1 *
      ∏ i, actualOriginalNativeNodeWeightValue K e i ^ (oldClass D).2 (indexOf i) :=
  root_ratio e _ _ ha hb t (old_degree D u)

theorem product_native :
    ∏ i, actualOriginalNativeNodeWeightValue K e i = actualOriginalNativePeriodValue K e ^ (-3:ℤ) := by
  simp_rw [actual_original_native_node_weight_value,actual_original_native_period_value]
  rw [← map_prod,nodeWeight_prod,map_zpow₀]

theorem pole_ratio (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (t : Matches e (canonical-fast) a b) :
    rootPoint b / rootPoint a = actualOriginalNativePeriodValue K e ^ (-4:ℤ) := by
  obtain ⟨_,u,v,d⟩ := pole_degrees
  rw [ratio_of_old e _ v ha hb t,u]
  simp_rw [d]
  have n : actualOriginalNativePeriodValue K e ≠ 0 := by
    rw [actual_original_native_period_value]; exact (map_ne_zero e).mpr w_ne
  rw [prod_zpow,product_native,← zpow_mul,← zpow_add₀ n]
  norm_num

end
end EPI.Elliptic.MarkedCubic
