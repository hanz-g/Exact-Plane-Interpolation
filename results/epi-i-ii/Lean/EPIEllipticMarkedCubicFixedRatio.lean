import EPIEllipticMarkedCubicComposeAxes

/-! The normalized change multiplies both special coordinates by the same unit. Thus even the leading coefficient of the cubic may remain arbitrary. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open TauCeti WeierstrassCurve PowerSeries Binary
open scoped LaurentSeries PowerSeries.WithPiTopology Valued Classical
attribute [local instance] discreteK discreteK' laurentRank
variable {K : Type*} [Field K]
local notation "PS" => PowerSeries K
variable {q : (LaurentSeries K)ˣ} (hq : ‖(q:LaurentSeries K)‖ < 1)
variable (W W' : WeierstrassCurve (PowerSeries K))
variable (g : Axes (PowerSeries K)) (Z U V : PowerSeries K) (a : K)

def Axes.Label : Prop :=
  let U' := g.first Z U
  let V' := g.second Z U V
  constantCoeff (U'+V') ≠ 0 ∧ constantCoeff V' = a*constantCoeff (U'+V')

theorem Axes.preserve_ratio {c : VariableChange PS} (k : Anchored c) :
    (g.thenChange c).Label Z U V a ↔ g.Label Z U V a := by
  obtain ⟨x,y⟩ := g.then_point c Z U V
  simp only [Label,x,y,xChange,yChange,map_add,map_mul,map_pow,k.scale,k.shift,k.shear,
    k.offset,one_pow,one_mul,zero_mul,mul_zero,add_zero]

end
end EPI.Elliptic.MarkedCubic
