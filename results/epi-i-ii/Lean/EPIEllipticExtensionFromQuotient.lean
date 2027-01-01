import EPIEllipticExtensionLineEnd

/-! If the quotient is a line and has no maps to the unit, a nonsplit extension receives no maps from its quotient. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
variable {A B M N : X.Modules} {F : X.Modules ≌ X.Modules}
    (s : unitLine X ≅ F.functor.obj B)


include s in
theorem no_return (R : ExtRow (unitLine X) B)
    (b : Module.finrank K (Cohomology (unitLine X) 0) = 1)
    (m : Subsingleton (B ⟶ unitLine X))
    (u : ¬ ∃ f : B ⟶ R.E, f ≫ R.p = 𝟙 B) :
    Subsingleton (B ⟶ R.E) := by
  have zero (f : B ⟶ R.E) : f = 0 := by
    have h : f ≫ R.p = 0 := by
      by_contra z
      have := line_iso s b (f ≫ R.p) z
      exact u ⟨inv (f ≫ R.p) ≫ f,by rw [Category.assoc,IsIso.inv_hom_id]⟩
    obtain ⟨g,e⟩ := KernelFork.IsLimit.lift' R.short.fIsKernel f h
    change g ≫ R.i = f at e
    rw [← e,m.elim g 0,zero_comp]
  exact ⟨fun f g => (zero f).trans (zero g).symm⟩

end
end EPI.ExtRow
