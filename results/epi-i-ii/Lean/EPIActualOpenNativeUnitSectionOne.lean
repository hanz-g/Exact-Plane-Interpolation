import EPIActualOpenNativeDualTensorEvaluation

/-! The actual native unit-section correspondence sends the structure
section one to the actual identity on the restricted structure module. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.ActualOpenDualFrame
universe u
variable {X : Scheme.{u}}

private abbrev O : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- The true structure-sheaf element 1 is the identity under the native
unit correspondence, with the same actual open and scalar transport. -/
theorem nativeOpenUnitSectionLinearEquiv_one (U : X.Opens) :
    nativeOpenUnitSectionLinearEquiv (O (X := X)) U (1 : Γ(X,U)) =
      𝟙 ((O (X := X)).restrict U.ι) := by
  let W : U.toScheme.Opens := ⊤
  let h : U ⟶ U.ι ''ᵁ W := eqToHom U.ι_image_top.symm
  let m := (O (X := X)).restrictAppIso U.ι W
  let w := Scheme.Modules.Hom.app (X := U.toScheme) (restrictUnitIso U.ι).inv W
    (1 : Γ(U.toScheme,W))
  have hw : m.hom w = (1 : Γ(X,U.ι ''ᵁ W)) := by
    change (U.ι.appIso W).inv (1 : Γ(U.toScheme,W)) = _
    exact (U.ι.appIso W).inv.hom.map_one
  let E := nativeOpenUnitSectionLinearEquiv (O (X := X)) U
  let a : Γ((O (X := X)),U) := (1 : Γ(X,U))
  let idO : (O (X := X)).restrict U.ι ⟶ (O (X := X)).restrict U.ι := 𝟙 _
  have hc : a = E.symm idO := by
    change (1 : Γ(X,U)) = nativeOpenTopLinearEquiv (O (X := X)) U
      (localHomEquiv U (O (X := X)) (restrictUnitIso U.ι).symm ((O (X := X)).restrict U.ι) idO)
    rw [localHomEquiv_apply]
    change (1 : Γ(X,U)) = X.presheaf.map h.op (m.hom w)
    rw [hw]
    exact (X.presheaf.map h.op).hom.map_one.symm
  exact (congrArg E hc).trans (E.apply_symm_apply idO)

end EPI.ActualOpenDualFrame
