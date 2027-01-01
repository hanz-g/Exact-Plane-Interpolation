import BiranIINativeMarkedReesTwistTwoArm

/-! The actual native marked Rees chart in the given scheme supplies
quotient-section lifting over every principal refinement of its base
open, when the specified actual line compares with its native twist. -/
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
open BiranII.NativeOpenChartPrincipalLift BiranII.NativeMarkedReesGeometry
open BiranII.NativeMarkedReesIntersectionDifference BiranII.NativeMarkedReesPivotFrame
open BiranII.NativeTwoArmLineData BiranII.NativeMarkedReesTwistTwoArm

namespace BiranII.NativeMarkedReesChartPrincipalLift
universe u
set_option autoImplicit false
noncomputable section

theorem actual_native_marked_rees_chart_principal_lift
    {X Y : Scheme.{u}} (p : X ⟶ Y) (D : Y.Opens)
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    {R : Type u} [CommRing R] (J : Ideal R) {a b : R} (ha : a ∈ J) (hb : b ∈ J)
    (hJ : Ideal.span ({a,b} : Set R) = J) (n : ℕ)
    [IsIntegral (Proj (reesAlgebra.grade J))]
    (j : Proj (reesAlgebra.grade J) ⟶ X) [IsOpenImmersion j]
    (hRange : j.opensRange = p ⁻¹ᵁ D)
    (e : S.X₁.restrict j ≅ Proj.twistingSheaf (reesAlgebra.grade J) (n : ℤ))
    (s : Γ(Y,D)) :
    Function.Surjective (S.g.app (p ⁻¹ᵁ (Y.basicOpen s))) := by
  let N : (Proj (reesAlgebra.grade J)).Modules := Proj.twistingSheaf (reesAlgebra.grade J) (n : ℤ)
  obtain ⟨P⟩ := actual_native_marked_rees_twist_two_arm_data J ha hb hJ n
  exact native_open_chart_principal_lift_of_data j p D hRange S hS N e P s

end
end BiranII.NativeMarkedReesChartPrincipalLift
