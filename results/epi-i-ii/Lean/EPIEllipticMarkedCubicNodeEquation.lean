import EPIEllipticMarkedCubicOrientedInvariants

/-! The oriented special equation is the nodal cubic with its origin at infinity. Its two moduli coefficients are 1 and -1. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve PowerSeries
variable {K : Type*} [Field K] [CharZero K]
local notation "P" => PowerSeries K
variable (W W' : WeierstrassCurve (PowerSeries K))

def nodal (K : Type*) [Field K] : WeierstrassCurve K := ⟨1,0,0,0,0⟩

def AtNode (W : WeierstrassCurve (PowerSeries K)) : Prop :=
  W.map constantCoeff = nodal K

omit [CharZero K] in
theorem AtNode.coeffs (a : AtNode W) :
    constantCoeff W.a₁ = 1 ∧ constantCoeff W.b₂ = 1 ∧ constantCoeff W.a₃ = 0 ∧
    constantCoeff W.c₄ = 1 ∧ constantCoeff W.c₆ = -1 ∧ constantCoeff W.Δ = 0 := by
  rw [← map_a₁,← map_b₂,← map_a₃,← map_c₄,← map_c₆,← map_Δ,show W.map constantCoeff = _ from a]
  simp [nodal,b₂,b₄,b₆,b₈,c₄,c₆,Δ]

theorem common_scale (h : AtNode W) (h' : AtNode W')
    (j : W.c₄^3 * W'.Δ = W'.c₄^3 * W.Δ) :
    ∃ u : Pˣ, constantCoeff u.val = 1 ∧ W.c₄ = u.val^4*W'.c₄ ∧ W.c₆ = u.val^6*W'.c₆ := by
  obtain ⟨_,_,_,a,b,_⟩ := AtNode.coeffs W h
  obtain ⟨_,_,_,l,t,_⟩ := AtNode.coeffs W' h'
  exact oriented_invariants W W' a l b t j

end
end EPI.Elliptic.MarkedCubic
