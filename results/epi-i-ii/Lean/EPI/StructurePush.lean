import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import TauCeti.AlgebraicGeometry.IdealSheaf.Module

/-! A qcqs source with the correct global ring over an affine base has
the correct structure sections over every open of that base. -/
namespace EPI.StructurePush
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {X Y : Scheme.{u}}

/-- The canonical morphism of sheaves of rings. -/
def comparison (f : X ⟶ Y) :
    Y.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat f.base).obj X.sheaf :=
  ⟨f.c⟩

theorem comparison_app (f : X ⟶ Y) (U : Y.Opens) :
    (comparison f).hom.app (op U) = f.app U := rfl

theorem on_all (f : X ⟶ Y) [IsIso (comparison f)] (U : Y.Opens) :
    IsIso (f.app U) := by
  have h := (TopCat.Sheaf.forget CommRingCat Y).map_isIso (comparison f)
  exact @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ h (op U)

variable [CompactSpace X] [QuasiSeparatedSpace X]

theorem toSpec_comparison :
    IsIso (comparison X.toSpecΓ) := by
  refine TopCat.Sheaf.isIso_iff_isIso_basis (φ := comparison X.toSpecΓ)
    PrimeSpectrum.isBasis_basic_opens ?_
  intro r
  exact isIso_ΓSpec_adjunction_unit_app_basicOpen r

theorem affine_app [IsAffine Y] (f : X ⟶ Y) [IsIso f.appTop] (U : Y.Opens) :
    IsIso (f.app U) := by
  have hi := toSpec_comparison (X := X)
  let V := Y.toSpecΓ ''ᵁ U
  have h : IsIso ((f ≫ Y.toSpecΓ).app V) := by
    rw [Scheme.toSpecΓ_naturality,Scheme.Hom.comp_app]
    exact IsIso.comp_isIso' inferInstance (on_all X.toSpecΓ _)
  rw [Scheme.Hom.comp_app] at h
  have e := @IsIso.of_isIso_comp_left _ _ _ _ _ (Y.toSpecΓ.app V) (f.app (Y.toSpecΓ ⁻¹ᵁ V)) inferInstance h
  unfold V at e
  rwa [Scheme.Hom.preimage_image_eq] at e

theorem affine_comparison [IsAffine Y] (f : X ⟶ Y) [IsIso f.appTop] :
    IsIso (comparison f) := by
  refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (TopCat.Sheaf.forget CommRingCat Y) ?_ inferInstance
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro U
  exact affine_app f U.unop

end
end EPI.StructurePush
