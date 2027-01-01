import EPIDualNumberFibre

/-! Equations and square-zero parameter on any chosen model of the fibre. -/
namespace EPI.ExtRow.Thickening
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {K : Type u} [Field K] {X Z : Scheme.{u}} {i : Z ⟶ X}
    {f : X ⟶ Spec (CommRingCat.of (DualNumber K))} {p : Z ⟶ Spec (CommRingCat.of K)}

theorem dual_model [Flat f] (h : IsPullback i p f (Spec.map (reduction K))) :
    IsClosedImmersion i ∧
    ∃ T : Thickening (parameterOn K f) (central i), T.p = quotient i :=
  ⟨fibre_closed f (reduction K) h (surj K),
    flat_fibre_of_square f (reduction K) DualNumber.eps h (surj K) (eps_kernel K) (eps_exact K)⟩

end
end EPI.ExtRow.Thickening
