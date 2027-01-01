import EPIEllipticExtensionScalarEnd

/-! Every map to the unit vanishes on a nonsplit extension with a rigid quotient. -/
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


theorem no_functional (R : ExtRow (unitLine X) B)
    (b : Module.finrank K (Cohomology (unitLine X) 0) = 1)
    (m : Subsingleton (B ⟶ unitLine X))
    (u : ¬ ∃ f : B ⟶ R.E, f ≫ R.p = 𝟙 B) :
    Subsingleton (R.E ⟶ unitLine X) := by
  have zero (f : R.E ⟶ unitLine X) : f = 0 := by
    have h : R.i ≫ f = 0 := by
      by_contra z
      have := unit_iso b _ z
      let d := ShortComplex.Splitting.ofExactOfRetraction R.sc R.short.exact
        (f ≫ inv (R.i ≫ f)) (by change R.i ≫ _ = _; rw [← Category.assoc,IsIso.hom_inv_id])
        R.short.epi_g
      exact u ⟨d.s,d.s_g⟩
    obtain ⟨g,e⟩ := CokernelCofork.IsColimit.desc' R.short.gIsCokernel f h
    change R.p ≫ g = f at e
    rw [← e,m.elim g 0,comp_zero]
  exact ⟨fun f g => (zero f).trans (zero g).symm⟩

end
end EPI.ExtRow
