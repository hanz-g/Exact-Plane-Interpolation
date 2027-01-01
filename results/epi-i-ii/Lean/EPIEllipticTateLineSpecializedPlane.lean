import EPIEllipticMarkedChartPlaneMatching

/-! Scalar extension preserves the cubic and all three centre equations in one common, unnormalised frame. -/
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


theorem PlaneCoordinates.specialize (p : Kˣ) :
    let x := overGerm S hq (by decide) p r.x
    let y := overGerm S hq (by decide) p r.y
    let z := overGerm S hq (by decide) p r.z
    y^2*z+x*y*z=x^3+C (algebraMap K S (tateCurveAt q hq).a₄)*x*z^2+
      C (algebraMap K S (tateCurveAt q hq).a₆)*z^3 := by
  have w := r.equation_jet p
  dsimp only at w
  simpa only [overGerm,map_add,map_mul,map_pow,map_C] using
    congrArg (PowerSeries.map (algebraMap K S)) w

omit [CharZero K] in
theorem PlaneCoordinates.affine (h : p ∉ Subgroup.zpowers q) :
    atValue S hq (by decide) p r.z ≠ 0 ∧
    atValue S hq (by decide) p r.x =
      algebraMap K S (tateUniformizationX q p) * atValue S hq (by decide) p r.z ∧
    atValue S hq (by decide) p r.y =
      algebraMap K S (tateUniformizationY q p) * atValue S hq (by decide) p r.z := by
  have k := mt (tateTheta_eq_zero_iff _ _ hq).mp h
  simp only [atValue,r.base,r.xval p h,r.yval p h,map_mul]
  exact ⟨(map_ne_zero_iff (algebraMap K S) (algebraMap K S).injective).mpr (pow_ne_zero 3 k),mul_comm _ _,mul_comm _ _⟩

end
end EPI.Elliptic.TateLine
