import Mathlib.AlgebraicGeometry.Modules.Sheaf
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction

/-! The inverse of the actual open sheafification comparison sends the
unit on the smaller site to the restriction of the unit on the original
site. This is not a new tensor restriction comparison. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPI.ActualLiteralOpenSheafificationUnit
universe u
variable {X : Scheme.{u}} (U : X.Opens)

private abbrev topology (S : Scheme.{u}) := Opens.grothendieckTopology ↥S
private abbrev F := U.ι.opensFunctor
private abbrev R : Sheaf (topology U.toScheme) RingCat.{u} :=
  ((F U).sheafPushforwardContinuous RingCat.{u} (topology U.toScheme) (topology X)).obj
    X.ringCatSheaf
private abbrev pushed (P : PresheafOfModules.{u} X.ringCatSheaf.obj) :
    PresheafOfModules.{u} (R U).obj :=
  (PresheafOfModules.pushforward (F := F U)
    (TauCeti.SheafOfModules.pushforwardRingIso (J := topology U.toScheme)
      (K := topology X) (F U) X.ringCatSheaf).inv).obj P

/-- The exact comparison on the chosen canonical unit map. -/
theorem actual_open_pushforward_sheafification_inverse_comp_unit
    (P : PresheafOfModules.{u} X.ringCatSheaf.obj) :
    (PresheafOfModules.sheafificationAdjunction (𝟙 (R U).obj)).unit.app (pushed U P) ≫
      (TauCeti.SheafOfModules.pushforwardSheafificationIso
        (J := topology U.toScheme) (K := topology X) (F U) X.ringCatSheaf P).inv.val =
    TauCeti.SheafOfModules.pushforwardToSheafify
      (J := topology U.toScheme) (K := topology X) (F U) X.ringCatSheaf P := by
  rw [TauCeti.SheafOfModules.pushforwardSheafificationIso_inv]
  exact TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom _

end EPI.ActualLiteralOpenSheafificationUnit
