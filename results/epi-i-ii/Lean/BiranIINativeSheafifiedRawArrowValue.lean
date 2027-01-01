import EPIActualSiteTensorPureSection

/-! Generic exact native sheafification map and its adjunction-unit
value, on a fixed raw presheaf and target sheaf. This separates the
universal triangle from any large actual geometric projection. -/
namespace BiranII.NativeSheafifiedRawArrowValue
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
abbrev NativeRaw (Y : Scheme.{u}) := PresheafOfModulesOfCommRing.{u} Y.sheaf.obj
abbrev Sh (Y : Scheme.{u}) := PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)
abbrev eta {Y : Scheme.{u}} (P : NativeRaw Y) :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app P

def nativeSheafifiedRawArrow {Y : Scheme.{u}} {P : NativeRaw Y} {N : Y.Modules}
    (g : P ⟶ N.val) : (Sh Y).obj P ⟶ N :=
  (Sh Y).map g ≫ (TauCeti.SheafOfModules.sheafificationIso Y.ringCatSheaf N).hom

theorem actual_native_sheafified_raw_arrow_unit
    {Y : Scheme.{u}} {P : NativeRaw Y} {N : Y.Modules} (g : P ⟶ N.val) :
    eta P ≫ (nativeSheafifiedRawArrow g).val = g :=
  TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom
    (R := Y.ringCatSheaf) (P := P) (M := N) g

theorem actual_native_sheafified_raw_arrow_value
    {Y : Scheme.{u}} {P : NativeRaw Y} {N : Y.Modules}
    (g : P ⟶ N.val) (U : Y.Opens) (x : P.obj (op U)) :
    (nativeSheafifiedRawArrow g).val.app (op U) ((eta P).app (op U) x) =
      g.app (op U) x :=
  congrArg (fun a : P ⟶ N.val => a.app (op U) x) (actual_native_sheafified_raw_arrow_unit g)

end
end BiranII.NativeSheafifiedRawArrowValue
