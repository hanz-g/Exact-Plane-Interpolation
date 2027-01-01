import EPIActualNativeIdealOpenModuleRestriction
import EPIActualNativePulledFrameUnit

/-! Literal section trace of the native open-ideal pullback
isomorphism on actual inverse-image opens, needed for reading
the actual codimension-two conormal basis. -/
noncomputable section
namespace EPI.ActualNativeOpenIdealPullUnitTrace
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativeIdealOpenModuleRestriction
open EPI.ActualNativePullbackSections EPI.ActualNativePulledFrameUnit
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_native_open_ideal_pull_unit_included
    {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y) [IsOpenImmersion f]
    (U : Y.Opens) (s : Γ(I.sheaf,U)) :
    (I.comap f).sheafι.app (f ⁻¹ᵁ U)
      ((actualNativeOpenIdealPullbackIso I f).hom.app (f ⁻¹ᵁ U)
        (actualNativePullSection f I.sheaf U s)) =
      f.app U (I.sheafι.app U s) := by
  let V := f ⁻¹ᵁ U
  let W := f ''ᵁ V
  let r : W ⟶ U := homOfLE (f.image_preimage_le U)
  let z : Γ(I.sheaf.restrict f,V) := ((restrictAdjunction f).unit.app I.sheaf).app U s
  let e := (restrictFunctorIsoPullback f).app I.sheaf
  let g := actualNativeOpenIdealRestrictionHom I f
  have h₁ : e.hom.app V z=actualNativePullSection f I.sheaf U s :=
    actual_native_open_restrict_to_pullback_on_unit f I.sheaf U s
  have h₂ : e.inv.app V (e.hom.app V z)=z :=
    congrArg (fun a : I.sheaf.restrict f ⟶ I.sheaf.restrict f => a.app V z) e.hom_inv_id
  have h₃ : (actualNativeOpenIdealPullbackIso I f).hom.app V
      (actualNativePullSection f I.sheaf U s)=g.app V z := by
    change g.app V (e.inv.app V (actualNativePullSection f I.sheaf U s)) = _
    exact congrArg (g.app V).hom ((congrArg (e.inv.app V).hom h₁.symm).trans h₂)
  have h₄ : (I.sheaf.restrictAppIso f V).hom z=I.sheaf.presheaf.map r.op s := rfl
  have h₅ : I.sheafι.app W (I.sheaf.presheaf.map r.op s) =
      Y.presheaf.map r.op (I.sheafι.app U s) :=
    ConcreteCategory.congr_hom (I.sheafι.mapPresheaf.naturality r.op) s
  have h₆ : Y.presheaf.map r.op≫(f.appIso V).hom=f.app U := by
    rw [Scheme.Hom.appIso_hom',Scheme.Hom.map_appLE,Scheme.Hom.appLE_eq_app]
  have h₇ : (I.comap f).sheafι.app V (g.app V z) =
      (f.appIso V).hom (I.sheafι.app W ((I.sheaf.restrictAppIso f V).hom z)) :=
    actualNativeOpenIdealRestrictionHom_read I f V z
  have h₈ : (f.appIso V).hom (I.sheafι.app W ((I.sheaf.restrictAppIso f V).hom z)) =
      (f.appIso V).hom (Y.presheaf.map r.op (I.sheafι.app U s)) :=
    congrArg (f.appIso V).hom ((congrArg (I.sheafι.app W).hom h₄).trans h₅)
  have h₉ : (f.appIso V).hom (Y.presheaf.map r.op (I.sheafι.app U s)) =
      f.app U (I.sheafι.app U s) :=
    ConcreteCategory.congr_hom h₆ (I.sheafι.app U s)
  exact (congrArg ((I.comap f).sheafι.app V).hom h₃).trans (h₇.trans (h₈.trans h₉))

end EPI.ActualNativeOpenIdealPullUnitTrace
