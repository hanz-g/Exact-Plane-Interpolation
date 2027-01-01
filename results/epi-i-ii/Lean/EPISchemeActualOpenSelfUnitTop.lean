import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! Restricting a module section to the whole of the open subscheme.
The right side uses the actual restriction isomorphism on sections. -/
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.SchemeActualOpenSelfUnitTop

universe u
noncomputable section
variable {X : Scheme.{u}} (U : X.Opens) (M : X.Modules)

abbrev selfPreimage := U.ι ⁻¹ᵁ U

def topToSelf : (⊤ : U.toScheme.Opens) ⟶ selfPreimage U :=
  homOfLE U.ι_preimage_self.ge

def sectionOnOpenTop (s : Γ(M, U)) : Γ(M.restrict U.ι, ⊤) :=
  (M.restrictAppIso U.ι ⊤).inv (M.presheaf.map (eqToHom U.ι_image_top).op s)

theorem restrictUnit_app_top (s : Γ(M, U)) :
    (M.restrict U.ι).presheaf.map (topToSelf U).op
      (((restrictAdjunction U.ι).unit.app M).app U s) = sectionOnOpenTop U M s := by
  let a := (homOfLE (U.ι.image_preimage_le U)).op
  let b := (homOfLE (Scheme.Hom.image_mono U.ι U.ι_preimage_self.ge)).op
  change M.presheaf.map b (M.presheaf.map a s) =
    M.presheaf.map (eqToHom U.ι_image_top).op s
  rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]
  rfl

end
end EPI.SchemeActualOpenSelfUnitTop
