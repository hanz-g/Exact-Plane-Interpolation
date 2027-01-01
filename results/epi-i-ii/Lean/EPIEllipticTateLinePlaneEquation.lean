import EPIEllipticTateLinePlaneProducts

/-! Check the exact cubic identity at degree nine by uniqueness away from the identity. It then holds in every formal disc. -/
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


omit [CharZero K] in
theorem PlaneCoordinates.equation :
    term r.y r.y r.z + term r.x r.y r.z =
      term r.x r.x r.x + (tateCurveAt q hq).a₄ • term r.x r.z r.z + (tateCurveAt q hq).a₆ • term r.z r.z r.z := by
  classical
  apply unique hq (by decide) {1}
  intro u hu
  have h : u ∉ Subgroup.zpowers q :=
    fun e => hu (Finset.mem_singleton.mpr ((QuotientGroup.eq_one_iff _).mpr e))
  simp only [map_add,_root_.map_smul,smul_eq_mul,value_term,r.base,r.xval u h,r.yval u h]
  have k := curve_value hq h
  dsimp only at k
  linear_combination (tateTheta q u)^9 * k

theorem PlaneCoordinates.equation_jet (p : Kˣ) :
    let F := readTheta hq p (-1) (show 0 < 3 by decide)
    (F r.y)^2 * F r.z + F r.x * F r.y * F r.z =
      (F r.x)^3 + C (tateCurveAt q hq).a₄ * F r.x * (F r.z)^2 + C (tateCurveAt q hq).a₆ * (F r.z)^3 := by
  have h := congrArg (readTheta hq p ((-1)*(-1)*(-1)) (show 0 < 9 by decide)) r.equation
  simp only [map_add,_root_.map_smul,read_term,PowerSeries.smul_eq_C_mul] at h
  dsimp only
  convert h using 1 <;> ring

end
end EPI.Elliptic.TateLine
