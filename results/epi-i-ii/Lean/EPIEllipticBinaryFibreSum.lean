import EPIEllipticBinaryTraceProduct

/-! Fibre evaluation in the formal variable near the trace coordinate. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
local notation "P₁" => PowerSeries (PowerSeries K)


theorem Decay.outer {ι : Type*} {u : ι → P₀} (a : Decay u)
    (t : ι → P₁) : Summable (fun i => C (u i) * t i) := by
  rw [WithPiTopology.summable_iff_summable_coeff]
  intro r
  simp only [coeff_C_mul]
  exact (a.weigh _).summable

theorem insert {ι : Type*} {u : ι → P₀} {w : P₀}
    (h : HasSum u w) (b : P₁) : HasSum (fun i => C (u i) * b) (C w * b) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro r
  simp only [coeff_C_mul]
  exact h.mul_right _

def twice (x : P₁) (f : ℤ → P₀) := ∑' d, C (f d) * tr x d

theorem double_sum (x : P₁) (a : Decay f) :
    HasSum (fun d => C (f d) * tr x d) (twice x f) :=
  (a.outer _).hasSum

theorem sum_conv (x : P₁) (a : Decay f) (b : Decay g) :
    HasSum (fun y : ℤ × ℤ => C (f y.1 * g y.2) * tr x (y.1+y.2)) (twice x (conv f g)) := by
  have z := ((a.prod b).outer (fun y => tr x (y.1+y.2))).hasSum
  have t := (shear.hasSum_iff).mpr z
  have r := t.prod_fiberwise (g := fun d => C (conv f g d) * tr x d) (by
    intro d
    simp only [Function.comp_apply,shear,Equiv.coe_fn_mk,show ∀ i : ℤ, i + (d-i) = d from by intro i;omega]
    exact insert (conv_sum a b d) _)
  rw [← (r.unique (double_sum x (a.conv b)))]
  exact z

end
end EPI.Elliptic.Binary
