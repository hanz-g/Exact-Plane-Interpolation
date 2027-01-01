import BiranIINativeCountableGenericBasicOpens

namespace BiranII.NativeCountableGenericBasicOpens.Literal
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

/-- The actual principal open family on the chosen model is countable and
can be pulled back along every surjective map without losing nonemptiness.
The inverse-image membership test is precisely genericity of the image. -/
theorem literal_actual_native_countable_generic_open_pullback
    (k : Type u) [Field k] [Countable k]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] {T : Scheme.{u}} (g : T ⟶ X)
    (hg : Function.Surjective g) :
    ∃ U : X.Opens, IsAffineOpen U ∧ genericPoint X ∈ U ∧
      Countable {f : Γ(X,U) // f ≠ 0} ∧
      (∀ d : {f : Γ(X,U) // f ≠ 0}, g ⁻¹ᵁ X.basicOpen d.1 ≠ ⊥) ∧
      (∀ x : T, g x = genericPoint X ↔
        ∀ d : {f : Γ(X,U) // f ≠ 0}, x ∈ g ⁻¹ᵁ X.basicOpen d.1) := by
  obtain ⟨U,hU,hη,hC,hN,hChar⟩ := actual_native_countable_generic_basic_opens k p
  let _ : Countable Γ(X,U) := hC
  refine ⟨U,hU,hη,inferInstance,?_,?_⟩
  · intro d
    obtain ⟨y,hy⟩ := (Opens.ne_bot_iff_nonempty _).mp (hN d)
    obtain ⟨x,hx⟩ := hg y
    apply (Opens.ne_bot_iff_nonempty _).mpr
    refine ⟨x,?_⟩
    change g x ∈ X.basicOpen d.1
    rw [hx]
    exact hy
  · intro x
    exact hChar (g x)

end
end BiranII.NativeCountableGenericBasicOpens.Literal
