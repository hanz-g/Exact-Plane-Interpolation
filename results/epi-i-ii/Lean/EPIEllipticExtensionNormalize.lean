import EPIEllipticExtensionSimple

/-! The one-dimensional global section space recovers the marked inclusion up to a unique scalar. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
variable {A B M N : X.Modules}
open Module


theorem normalized (R : ExtRow (unitLine X) B) (S : ExtRow (unitLine X) M)
    (l : finrank K Γ(S.E,⊤) = 1) (e : R.E ≅ S.E) :
    ∃ g : R.E ≅ S.E, R.i ≫ g.hom = S.i := by
  obtain ⟨a,h,_⟩ := one_section l (R.i ≫ e.hom) S.i
  have z : a ≠ 0 := by
    intro p
    rw [p,map_zero,globalSectionsSmul_zero,comp_zero] at h
    exact nonzero_mono l S.i ((congrArg S.E.unitHomEquivTop h.symm).trans S.E.unitHomEquivTop_zero)
  let u := Units.map (baseRingToGlobalSections K X).toMonoidHom (Units.mk0 a z)
  have : IsIso (S.E.globalSectionsSmul (baseRingToGlobalSections K X a)) :=
    isIso_globalSectionsSmul_units S.E u
  exact ⟨e ≪≫ asIso (S.E.globalSectionsSmul (baseRingToGlobalSections K X a)),(Category.assoc _ _ _).symm.trans h⟩

end
end EPI.ExtRow
