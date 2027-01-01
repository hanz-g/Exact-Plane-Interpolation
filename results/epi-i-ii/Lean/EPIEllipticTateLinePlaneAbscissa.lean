import EPIEllipticTateLineOriginCube

/-! Every trace fibre has at most two multiplicative classes. In particular the abscissa and the constant section are independent. -/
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


include hq in
omit [CharZero K] in
theorem other_abscissa (u : Kˣ) (hu : u ∉ Subgroup.zpowers q) :
    ∃ v ∉ Subgroup.zpowers q, tateUniformizationX q v ≠ tateUniformizationX q u := by
  classical
  let _ := infinite_point hq
  obtain ⟨v,w⟩ := avoid (q:=q) {1,(cl q u)⁻¹,cl q u}
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at w
  have hv : v ∉ Subgroup.zpowers q := mt (QuotientGroup.eq_one_iff _).mpr w.1
  refine ⟨v,hv,?_⟩
  rw [ne_eq,tateUniformizationX_eq_tateUniformizationX_iff _ hq hv hu,not_or]
  constructor
  · intro e
    apply w.2.1
    have f : cl q (u*v) = 1 := (QuotientGroup.eq_one_iff _).mpr e
    rwa [map_mul,mul_eq_one_iff_inv_eq,eq_comm] at f
  intro e
  apply w.2.2
  have f : cl q (u⁻¹*v) = 1 := (QuotientGroup.eq_one_iff _).mpr e
  rwa [map_mul,map_inv,inv_mul_eq_one,eq_comm] at f

omit [CharZero K] in
theorem PlaneCoordinates.x_ne (a : K) : r.x ≠ a • r.z := by
  intro h
  have e (u : Kˣ) (w : u ∉ Subgroup.zpowers q) : tateUniformizationX q u = a := by
    have b := r.xval u w
    rw [h,_root_.map_smul,smul_eq_mul,r.base,mul_comm a] at b
    exact mul_left_cancel₀ (pow_ne_zero 3 (mt (tateTheta_eq_zero_iff q u hq).mp w)) b.symm
  classical
  let _ := infinite_point hq
  obtain ⟨u,w⟩ := avoid (q:=q) {1}
  rw [Finset.mem_singleton] at w
  have hu : u ∉ Subgroup.zpowers q := mt (QuotientGroup.eq_one_iff _).mpr w
  obtain ⟨v,hv,m⟩ := other_abscissa (hq:=hq) u hu
  exact m ((e _ hv).trans (e _ hu).symm)

end
end EPI.Elliptic.TateLine
