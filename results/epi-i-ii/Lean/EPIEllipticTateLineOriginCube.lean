import EPIEllipticTateLineFlexKernel

/-! The line at infinity cuts out three times the origin. Its full series is the cube of the canonical theta parameter. -/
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


theorem origin_cube {f : Space q ((-1)*(-1)*(-1)) 3}
    (h : ∀ u : Kˣ, value hq (by decide) u f = tateTheta q u ^ 3) :
    readTheta hq 1 _ (by decide) f = taylor 2 1 (single q (-1)).val ^ 3 := by
  let g := single q (-1)
  have w : f = product (product g g) g := by
    apply unique hq (by decide) ∅
    intro u _
    rw [h,value_product hq (by decide) (by decide) (product g g) g,
      value_product hq (by decide) (by decide) g g]
    unfold g
    rw [value_single,neg_neg,one_mul,pow_succ,pow_two]
  rw [w]
  change taylor 2 1 (product (product g g) g).val = _
  rw [taylor_product (hq:=hq) (by decide) (by decide) (product g g) g,
    taylor_product (hq:=hq) (by decide) (by decide) g g,pow_succ,pow_two]

theorem PlaneCoordinates.z_order :
    AtOrder 3 (readTheta hq 1 _ (by decide) r.z) := by
  have v : ∀ f : Space q ((-1)*(-1)*(-1)) 3,
      (∀ u, value hq (by decide) u f = tateTheta q u ^ 3) →
      X^3 ∣ readTheta hq 1 _ (by decide) f := by
    intro f h
    rw [origin_cube (hq:=hq) h]
    apply pow_dvd_pow_of_dvd
    rw [X_dvd_iff,constant_taylor hq (by decide),value_single,neg_neg,one_mul,
      tateTheta_eq_zero_iff q 1 hq]
    exact Subgroup.one_mem _
  rw [neg_mul_neg,one_mul,one_mul] at v
  refine order_of_dvd (v _ r.base) fun k => ?_
  have w := readTheta_faithful hq (by decide) (by decide : 3 < 3+1) 1 _ r.z k
  classical
  let _ := infinite_point hq
  obtain ⟨u,l⟩ := avoid (q:=q) {1}
  have ne : tateTheta q u ≠ 0 := fun e => l (Finset.mem_singleton.mpr
    ((QuotientGroup.eq_one_iff _).mpr ((tateTheta_eq_zero_iff _ _ hq).mp e)))
  have e := r.base u
  rw [w,map_zero] at e
  exact pow_ne_zero 3 ne e.symm

end
end EPI.Elliptic.TateLine
