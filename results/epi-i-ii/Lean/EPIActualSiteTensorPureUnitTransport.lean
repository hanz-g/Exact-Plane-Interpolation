import EPIActualSiteTensorPureSection

/-! Left unitor on the exact named sheaf tensor, evaluated on the
sheafification image of a pure section. Split the sheafification triangle
and the underlying sectionwise unitor before the final readback. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false

namespace EPI.ActualSiteTensorSection
universe u
variable {X : Scheme.{u}}
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev PMod (X : Scheme.{u}) := PresheafOfModulesOfCommRing.{u} X.sheaf.obj
private abbrev asP (M : X.Modules) : PMod X := M.val
private abbrev Raw (N : X.Modules) := MonoidalCategory.tensorObj (C := PMod X) (asP (O X)) (asP N)
private abbrev Sh (X : Scheme.{u}) :=
  PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
private abbrev rawUnit (N : X.Modules) : Raw N ⟶ N.val := (λ_ (asP N)).hom
private abbrev eta (N : X.Modules) :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app (Raw N)

private def unitMap (N : X.Modules) : (Sh X).obj (Raw N) ⟶ N :=
  (Sh X).map (rawUnit N) ≫ (TauCeti.SheafOfModules.sheafificationIso X.ringCatSheaf N).hom

private theorem unitMap_eq (N : X.Modules) :
    (TauCeti.SheafOfModules.tensorProductUnitIsoLeft X.sheaf N).hom = unitMap N := by
  change 𝟙 ((Sh X).obj (Raw N)) ≫ unitMap N = unitMap N
  exact Category.id_comp _

private theorem unitMap_on_eta (N : X.Modules) :
    eta N ≫ (unitMap N).val = rawUnit N := by
  change (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app (Raw N) ≫
    (((Sh X).map (rawUnit N)) ≫ (TauCeti.SheafOfModules.sheafificationIso X.ringCatSheaf N).hom).val =
      rawUnit N
  exact TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom
    (R := X.ringCatSheaf) (P := Raw N) (M := N) (rawUnit N)

private theorem rawUnit_on_pure (N : X.Modules) (U : X.Opens) (r : Γ(X,U)) (s : Γ(N,U)) :
    (rawUnit N).app (op U) (r ⊗ₜ[Γ(X,U)] s) = r • s :=
  ModuleCat.MonoidalCategory.leftUnitor_hom_apply r s

theorem pureSection_tensorUnitIsoLeft (N : X.Modules) (U : X.Opens) (r : Γ(X,U)) (s : Γ(N,U)) :
    Scheme.Modules.Hom.app (X := X)
      (TauCeti.SheafOfModules.tensorProductUnitIsoLeft X.sheaf N).hom U
        (pureSection (O X) N U r s) = r • s := by
  have h := congrArg (fun f : Raw N ⟶ N.val => f.app (op U) (r ⊗ₜ[Γ(X,U)] s)) (unitMap_on_eta N)
  exact (congrArg (fun f : siteTensor (O X) N ⟶ N => f.app U (pureSection (O X) N U r s))
    (unitMap_eq N)).trans (h.trans (rawUnit_on_pure N U r s))

end EPI.ActualSiteTensorSection
