import EPIEllipticExtensionFromQuotient

/-! An endomorphism of the nonsplit extension is uniquely determined by its scalar on the subline. -/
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


theorem subline_detects (R : ExtRow A B)
    (m : Subsingleton (B ⟶ M)) {f g : R.E ⟶ M}
    (e : R.i ≫ f = R.i ≫ g) : f = g := by
  obtain ⟨l,u⟩ := CokernelCofork.IsColimit.desc' R.short.gIsCokernel (f-g)
    (show R.i ≫ (f-g) = 0 by rw [Preadditive.comp_sub,e,sub_self])
  change R.p ≫ l = f - g at u
  rw [m.elim l 0,comp_zero] at u
  exact sub_eq_zero.mp u.symm

include s in
theorem scalar_end (R : ExtRow (unitLine X) B)
    (b : Module.finrank K (Cohomology (unitLine X) 0) = 1)
    (l : Module.finrank K Γ(R.E,⊤) = 1)
    (m : Subsingleton (B ⟶ unitLine X))
    (u : ¬ ∃ f : B ⟶ R.E, f ≫ R.p = 𝟙 B) (f : R.E ⟶ R.E) :
    ∃! a : K, R.E.globalSectionsSmul (baseRingToGlobalSections K X a) = f := by
  obtain ⟨a,h,w⟩ := one_section l R.i (R.i ≫ f)
  exact ⟨a,subline_detects R (no_return s R b m u) h,
    fun c e => w c (congrArg (R.i ≫ ·) e)⟩

end
end EPI.ExtRow
