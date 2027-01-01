import EPIActualSiteLinearHomNativeRestriction

/-! The actual native Hom on an open has the ambient open coefficient
ring module structure, and its true restriction is semilinear. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.ActualOpenDualFrame
universe u
variable {X : Scheme.{u}} (M N : X.Modules)

/-- The carrier uses whole sheaf morphisms on the actual open. -/
abbrev nativeOpenHomSections (U : X.Opens) :=
  M.restrict U.ι ⟶ N.restrict U.ι

/-- The ambient coefficient acts via the actual restriction-to-open-top
ring map and postcomposition on the true restricted target. -/
@[instance_reducible]
def nativeOpenHomSectionsModule (U : X.Opens) :
    Module Γ(X,U) (nativeOpenHomSections M N U) :=
  Module.compHom (nativeOpenHomSections M N U)
    ((N.restrict U.ι).globalSectionsAction.comp U.topIso.inv.hom)

private theorem map_restrictFunctor_add {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] {A B : Y.Modules} (φ ψ : A ⟶ B) :
    (restrictFunctor f).map (φ + ψ) =
      (restrictFunctor f).map φ + (restrictFunctor f).map ψ := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  apply ConcreteCategory.hom_ext _ _
  intro s
  rfl

/-- Restriction preserves the native addition of sheaf morphisms. -/
theorem nativeOpenHomRestrict_add {U V : X.Opens} (f : V ⟶ U)
    (φ ψ : nativeOpenHomSections M N U) :
    nativeOpenHomRestrict M N f (φ + ψ) =
      nativeOpenHomRestrict M N f φ + nativeOpenHomRestrict M N f ψ := by
  simp only [nativeOpenHomRestrict, Iso.homCongr_apply, map_restrictFunctor_add,
    Preadditive.add_comp, Preadditive.comp_add]

/-- Semilinear restriction, with the genuine ambient scalar arrow. -/
def nativeOpenHomRestrictLinear {U V : X.Opens} (f : V ⟶ U) :
    letI : Module Γ(X,U) (nativeOpenHomSections M N U) := nativeOpenHomSectionsModule M N U
    letI : Module Γ(X,V) (nativeOpenHomSections M N V) := nativeOpenHomSectionsModule M N V
    nativeOpenHomSections M N U →ₛₗ[(X.presheaf.map f.op).hom] nativeOpenHomSections M N V := by
  letI : Module Γ(X,U) (nativeOpenHomSections M N U) := nativeOpenHomSectionsModule M N U
  letI : Module Γ(X,V) (nativeOpenHomSections M N V) := nativeOpenHomSectionsModule M N V
  exact
    { toFun := nativeOpenHomRestrict M N f
      map_add' := nativeOpenHomRestrict_add M N f
      map_smul' := fun r φ => nativeOpenHomRestrict_postScalar M N f φ r }

theorem nativeOpenHomRestrictLinear_apply {U V : X.Opens} (f : V ⟶ U)
    (φ : nativeOpenHomSections M N U) :
    nativeOpenHomRestrictLinear M N f φ = nativeOpenHomRestrict M N f φ :=
  rfl

end EPI.ActualOpenDualFrame
