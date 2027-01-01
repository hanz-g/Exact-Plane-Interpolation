import EPIPaperICommonGermMarkedCubic
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.BaseChange

/-! Ramified substitutions are continuous but generally change the norm. The two coefficients of the Tate equation still commute with them. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K] [CharZero K] {p : Kˣ}
open PowerSeries
open scoped Pointwise
variable {L : Type*} [NormedField L] [CompleteSpace L] [IsUltrametricDist L]
variable (f : K →+* L) (hf : Continuous f)


include hf in
omit [CharZero K] in
theorem continuous_four (g : ‖((Units.map f q : Lˣ):L)‖ < 1) :
    f (tateCurveAt q hq).a₄ = (tateCurveAt (Units.map f q) g).a₄ := by
  rw [tateCurveAt_a₄,tateCurveAt_a₄,tateCurveA₄_eq,tateCurveA₄_eq,map_mul,map_neg,
    map_divisorSumAt f hf 3 (q:K) hq]
  rw [map_ofNat]
  rfl

include hf in
omit [CharZero K] in
theorem continuous_six (g : ‖((Units.map f q : Lˣ):L)‖ < 1) :
    f (tateCurveAt q hq).a₆ = (tateCurveAt (Units.map f q) g).a₆ := by
  rw [tateCurveAt_a₆,tateCurveAt_a₆,tateCurveA₆_def,tateCurveA₆_def,
    Summable.map_tsum (summable_intCast_mul_pow (fun n ↦ coeff n tateCurve.a₆) hq) f hf]
  apply tsum_congr
  intro n
  simp

end
end EPI.Elliptic.TateLine
