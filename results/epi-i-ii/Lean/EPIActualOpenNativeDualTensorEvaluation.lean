import EPIActualSiteLinearHomOpenModules
import EPIPaperISexticOriginalCobleOldExceptionalLocalLinearDual
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! The local evaluation pairing for the actual dual module. Its value on
a pure tensor is composition with the native sheaf map of a true module
section, using the actual open coefficient isomorphism. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TensorProduct
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry TensorProduct

namespace EPI.ActualOpenDualFrame
universe u
variable {X : Scheme.{u}} (A B : X.Modules) (U : X.Opens)

private abbrev O : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- Linear transport from sections on the actual open scheme to the
ambient sheaf sections on that same open. -/
def nativeOpenTopLinearEquiv :
    letI : Module Γ(X,U) Γ(B.restrict U.ι,⊤) := Module.compHom _ U.topIso.inv.hom
    Γ(B.restrict U.ι,⊤) ≃ₗ[Γ(X,U)] Γ(B,U) := by
  letI : Module Γ(X,U) Γ(B.restrict U.ι,⊤) := Module.compHom _ U.topIso.inv.hom
  let m := B.restrictAppIso U.ι ⊤
  let g := B.presheaf.mapIso (eqToIso U.ι_image_top.symm).op
  let q := m ≪≫ g
  refine { toEquiv := Equiv.ofBijective q.hom (ConcreteCategory.bijective_of_isIso q.hom)
           map_add' := q.hom.hom.map_add
           map_smul' := fun r b => ?_ }
  let c : Γ(U.toScheme,⊤) := U.topIso.inv r
  change g.hom (m.hom (c • b)) = r • g.hom (m.hom b)
  have h₁ : m.hom (c • b) = (U.ι.appIso ⊤).inv c • m.hom b := rfl
  have h₂ :
      g.hom ((U.ι.appIso ⊤).inv c • m.hom b) =
        X.presheaf.map (eqToHom U.ι_image_top.symm).op ((U.ι.appIso ⊤).inv c) •
          g.hom (m.hom b) :=
    B.map_smul (eqToHom U.ι_image_top.symm) ((U.ι.appIso ⊤).inv c) (m.hom b)
  have h₃ :
      X.presheaf.map (eqToHom U.ι_image_top.symm).op ((U.ι.appIso ⊤).inv c) = r := by
    rw [Scheme.Opens.ι_appIso]
    exact U.topIso.inv_hom_id_apply r
  exact (congrArg g.hom h₁).trans (h₂.trans (congrArg (· • g.hom (m.hom b)) h₃))

/-- Linear correspondence sending an actual module section to its actual
local unit morphism, not to a free parameter. -/
def nativeOpenUnitSectionLinearEquiv :
    letI : Module Γ(X,U) (nativeOpenHomSections (O (X := X)) B U) :=
      nativeOpenHomSectionsModule (O (X := X)) B U
    Γ(B,U) ≃ₗ[Γ(X,U)] nativeOpenHomSections (O (X := X)) B U := by
  let H := nativeOpenHomSections (O (X := X)) B U
  let Q := B.restrict U.ι
  letI : Module Γ(X,U) H := nativeOpenHomSectionsModule (O (X := X)) B U
  letI : Module Γ(X,U) Γ(Q,⊤) := Module.compHom _ U.topIso.inv.hom
  letI : Module Γ(U.toScheme,⊤) H :=
    nativeHomGlobalSectionsModule ((O (X := X)).restrict U.ι) Q
  let E := localHomLinearEquiv U (O (X := X)) (restrictUnitIso U.ι).symm Q
  let E' : H ≃ₗ[Γ(X,U)] Γ(Q,⊤) :=
    { toEquiv := E.toEquiv
      map_add' := E.map_add
      map_smul' := fun r h => E.map_smul (U.topIso.inv r) h }
  exact (E'.trans (nativeOpenTopLinearEquiv B U)).symm

/-- The actual pointwise tensor pairing on an open. It uses the
structure-ring modules of the native Hom rather than bare morphism sets. -/
def nativeOpenDualTensorEvaluation :
    letI : Module Γ(X,U) (nativeOpenHomSections A (O (X := X)) U) :=
      nativeOpenHomSectionsModule A (O (X := X)) U
    letI : Module Γ(X,U) (nativeOpenHomSections A B U) := nativeOpenHomSectionsModule A B U
    Γ(B,U) ⊗[Γ(X,U)] nativeOpenHomSections A (O (X := X)) U →ₗ[Γ(X,U)]
      nativeOpenHomSections A B U := by
  letI : Module Γ(X,U) (nativeOpenHomSections A (O (X := X)) U) :=
    nativeOpenHomSectionsModule A (O (X := X)) U
  letI : Module Γ(X,U) (nativeOpenHomSections A B U) := nativeOpenHomSectionsModule A B U
  letI : Module Γ(X,U) (nativeOpenHomSections (O (X := X)) B U) :=
    nativeOpenHomSectionsModule (O (X := X)) B U
  let e := nativeOpenUnitSectionLinearEquiv B U
  refine TensorProduct.lift (LinearMap.mk₂ Γ(X,U) (fun b ξ => ξ ≫ e b) ?_ ?_ ?_ ?_)
  · intro b b' ξ
    rw [map_add, Preadditive.comp_add]
  · intro r b ξ
    rw [e.map_smul r b]
    change ξ ≫ e b ≫ (B.restrict U.ι).globalSectionsSmul (U.topIso.inv r) =
      (ξ ≫ e b) ≫ (B.restrict U.ι).globalSectionsSmul (U.topIso.inv r)
    exact (Category.assoc _ _ _).symm
  · intro b ξ ξ'
    exact Preadditive.add_comp _ _ _ _ _ _
  · intro r b ξ
    change (ξ ≫ ((O (X := X)).restrict U.ι).globalSectionsSmul (U.topIso.inv r)) ≫ e b =
      (ξ ≫ e b) ≫ (B.restrict U.ι).globalSectionsSmul (U.topIso.inv r)
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun k => ξ ≫ k) (globalSectionsSmul_naturality (e b) (U.topIso.inv r))).trans
        (Category.assoc _ _ _).symm)

theorem nativeOpenDualTensorEvaluation_tmul (b : Γ(B,U)) (ξ : nativeOpenHomSections A (O (X := X)) U) :
    letI : Module Γ(X,U) (nativeOpenHomSections A (O (X := X)) U) :=
      nativeOpenHomSectionsModule A (O (X := X)) U
    nativeOpenDualTensorEvaluation A B U (b ⊗ₜ[Γ(X,U)] ξ) =
      ξ ≫ nativeOpenUnitSectionLinearEquiv B U b :=
  rfl

end EPI.ActualOpenDualFrame
