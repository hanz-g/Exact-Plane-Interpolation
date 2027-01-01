import EPIEllipticMarkedCubicLinearTranslation

/-! A change fixing the special nodal parameter is obtained over the original power series ring, from the equality of cross products of the two j-invariants. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve PowerSeries
variable {K : Type*} [Field K] [CharZero K]
local notation "P" => PowerSeries K
variable (W W' : WeierstrassCurve (PowerSeries K))

structure Anchored (c : VariableChange (PowerSeries K)) : Prop where
  scale : constantCoeff c.u.val = 1
  shift : constantCoeff c.r = 0
  shear : constantCoeff c.s = 0
  offset : constantCoeff c.t = 0

theorem anchored_change (h : AtNode W) (h' : AtNode W')
    (j : W.c₄^3 * W'.Δ = W'.c₄^3 * W.Δ) :
    ∃ c : VariableChange P, Anchored c ∧ c • W = W' := by
  obtain ⟨u,hu,a,b⟩ := common_scale W W' h h' j
  refine ⟨translation W W' u,?_,translation_act W W' u a b⟩
  obtain ⟨x,y,z,_⟩ := AtNode.coeffs W h
  obtain ⟨l,m,n,_⟩ := AtNode.coeffs W' h'
  constructor <;> simp [translation,hu,x,y,z,l,m,n]

end
end EPI.Elliptic.MarkedCubic
