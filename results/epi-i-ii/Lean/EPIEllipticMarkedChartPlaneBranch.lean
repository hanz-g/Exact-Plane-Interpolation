import EPIEllipticMarkedChartBranchIsomorphism

/-! Homogeneous input in an arbitrary local frame, allowing a different unit on each branch. -/
namespace EPI.Elliptic.MarkedChart
noncomputable section
set_option autoImplicit false
open Module LinearMap PowerSeries ProductTest
open scoped Pointwise
variable {S : Type*} [Field S]
local notation "Dₛ" => PowerSeries S
variable {A B u v : S} {x y z w : PowerSeries S}


def Transverse (z x y : Dₛ) : Prop :=
  ∃ a b c : S, AtOrder 1 (a • z + b • x + c • y)

structure PlaneBranch (A B u v : S) (z x y : Dₛ) : Prop where
  unit : IsUnit z
  eqn : y^2*z+x*y*z=x^3+C A*x*z^2+C B*z^3
  fst : constantCoeff x = u*constantCoeff z
  snd : constantCoeff y = v*constantCoeff z
  transverse : Transverse z x y

theorem PlaneBranch.normal (h : PlaneBranch A B u v z x y) :
    ∃ p q, Branch A B u v p q ∧ Immersed p q ∧ x = p*z ∧ y = q*z := by
  obtain ⟨t,g⟩ := h.unit
  let p := x * (t⁻¹:Dₛˣ).val
  let q := y * (t⁻¹:Dₛˣ).val
  have a : x = p*z := by simp [p,← g,mul_assoc]
  have b : y = q*z := by simp [q,← g,mul_assoc]
  refine ⟨p,q,⟨?_,?_,?_⟩,?_,a,b⟩
  · have e := h.eqn
    rw [a,b] at e
    unfold Curve
    apply mul_right_cancel₀ (pow_ne_zero 3 h.unit.ne_zero)
    linear_combination e
  · have f := h.fst
    rw [a,map_mul] at f
    exact mul_right_cancel₀ (isUnit_iff_constantCoeff.mp h.unit).ne_zero f
  · have f := h.snd
    rw [b,map_mul] at f
    exact mul_right_cancel₀ (isUnit_iff_constantCoeff.mp h.unit).ne_zero f
  obtain ⟨l,m,n,f⟩ := h.transverse
  refine ⟨l,m,n,?_⟩
  rw [a,b] at f
  simp only [PowerSeries.smul_eq_C_mul] at f
  have k := f.unit_mul (t⁻¹).isUnit
  convert k using 1
  calc
    _ = (t⁻¹:Dₛˣ).val * z * (C l+C m*p+C n*q) := by simp [← g]
    _ = _ := by ring

end
end EPI.Elliptic.MarkedChart
