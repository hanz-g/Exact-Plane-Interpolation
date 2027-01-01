import EPIEllipticTateLinePlaneImmersion

/-! The gradient of the Tate equation survives any field extension. Either affine coordinate can serve as the local parameter according to this test. -/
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


omit [CharZero K] in
theorem gradient (h : p ∉ Subgroup.zpowers q) :
    let x := algebraMap K S (tateUniformizationX q p)
    let y := algebraMap K S (tateUniformizationY q p)
    y+y+x ≠ 0 ∨ x^2 + x*x + x^2 + algebraMap K S (tateCurveAt q hq).a₄ - y ≠ 0 := by
  have e := equation_tateUniformizationX_tateUniformizationY_of_notMem_zpowers q p hq h
  have v := WeierstrassCurve.Affine.equation_iff_nonsingular.mp e
  rw [WeierstrassCurve.Affine.nonsingular_iff] at v
  have k := v.2
  simp only [tateCurveAt_a₁,tateCurveAt_a₂,tateCurveAt_a₃,one_mul,mul_zero,zero_mul,
    add_zero,sub_zero] at k
  dsimp only
  rcases k with k|k
  · right
    intro a
    apply k
    apply (algebraMap K S).injective
    rw [map_add,map_mul,map_pow,map_ofNat]
    linear_combination -a
  left
  intro a
  apply k
  apply (algebraMap K S).injective
  rw [map_sub,map_neg]
  linear_combination a

end
end EPI.Elliptic.TateLine
