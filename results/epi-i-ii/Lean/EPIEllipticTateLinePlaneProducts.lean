import EPIEllipticTateLinePlaneExistence

/-! The homogeneous cubic terms live in a single degree-nine theta space. Both point evaluation and the full expansion preserve each product. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K] [CharZero K] {p : Kˣ}
open PowerSeries
open scoped Pointwise


def term (f g h : Space q c 3) : Space q (c*c*c) 9 := product (product f g) h

omit [CharZero K] in
theorem value_term (f g h : Space q c 3) (u : Kˣ) :
    value hq (by decide) u (term f g h) =
      value hq (by decide) u f * value hq (by decide) u g * value hq (by decide) u h := by
  unfold term
  rw [value_product hq (by decide) (by decide) (product f g) h,
    value_product hq (by decide) (by decide) f g]

theorem read_term (f g h : Space q c 3) (u : Kˣ) :
    readTheta hq u _ (by decide) (term f g h) =
      readTheta hq u _ (by decide) f * readTheta hq u _ (by decide) g *
      readTheta hq u _ (by decide) h := by
  change taylor 2 u (product (product f g) h).val = taylor 2 u f.val * taylor 2 u g.val *
    taylor 2 u h.val
  rw [taylor_product (hq:=hq) (by decide) (by decide) (product f g) h,
    taylor_product (hq:=hq) (by decide) (by decide) f g]

omit [CharZero K] in
theorem curve_value (hu : u ∉ Subgroup.zpowers q) :
    let x := tateUniformizationX q u
    let y := tateUniformizationY q u
    y ^ 2 + x*y = x ^ 3 + (tateCurveAt q hq).a₄ * x + (tateCurveAt q hq).a₆ := by
  have v := equation_tateUniformizationX_tateUniformizationY_of_notMem_zpowers q u hq hu
  rw [WeierstrassCurve.Affine.equation_iff] at v
  simp only [tateCurveAt_a₁,tateCurveAt_a₂,tateCurveAt_a₃,one_mul,zero_mul,add_zero] at v
  exact v

end
end EPI.Elliptic.TateLine
