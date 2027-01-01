import TauCeti.AlgebraicGeometry.Modules.Sections
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-! The native pullback unit for O, on its actual Γ rings, is the
same structure-section map. This is a library specialization, not
a polynomial-frame definition. -/

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.CriticalNativeUnitPullbackStructural

set_option autoImplicit false
noncomputable section
universe u

abbrev nativeUnit (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

def nativePullbackUnitIso {X Y : Scheme.{u}} (f : Y ⟶ X) :
    (Scheme.Modules.pullback f).obj (nativeUnit X) ≅ nativeUnit Y := by
  let _ : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint := by
    change (Scheme.Modules.pushforward f).IsRightAdjoint
    exact (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  let _ : (TopologicalSpace.Opens.map f.base).Final := inferInstance
  let h : (Scheme.Modules.pullback f).obj (nativeUnit X) ⟶ nativeUnit Y :=
    SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom
  let _ : IsIso h := by
    change IsIso (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom)
    infer_instance
  exact asIso h

theorem nativeUnit_pullback_app_structural {X Y : Scheme.{u}} (f : Y ⟶ X)
    (U : X.Opens) (a : Γ(X, U)) :
    ((Scheme.Modules.pushforward f).map (nativePullbackUnitIso f).hom).app U
      (((pullbackPushforwardAdjunction f).unit.app (nativeUnit X)).app U a) =
        (f.app U).hom a := by
  let _ : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint := by
    change (Scheme.Modules.pushforward f).IsRightAdjoint
    exact (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  let A := pullbackPushforwardAdjunction f
  let e := (nativePullbackUnitIso f).hom
  let t : nativeUnit X ⟶ (Scheme.Modules.pushforward f).obj (nativeUnit Y) :=
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  have he : A.homEquiv (nativeUnit X) (nativeUnit Y) e = t := by
    change (SheafOfModules.pullbackPushforwardAdjunction.{u} f.toRingCatSheafHom).homEquiv _ _
      (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) =
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
    exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  have hc : A.unit.app (nativeUnit X) ≫ (Scheme.Modules.pushforward f).map e = t :=
    (A.homEquiv_unit _ _ e).symm.trans he
  exact congrArg (fun g : nativeUnit X ⟶ (Scheme.Modules.pushforward f).obj (nativeUnit Y) ↦
    g.app U a) hc

theorem nativeUnit_pullback_app_isIso {X Y : Scheme.{u}} (f : Y ⟶ X)
    (U : X.Opens) (hf : IsIso (f.app U)) :
    IsIso (((pullbackPushforwardAdjunction f).unit.app (nativeUnit X)).app U) := by
  let α := ((pullbackPushforwardAdjunction f).unit.app (nativeUnit X)).app U
  let β := ((Scheme.Modules.pushforward f).map (nativePullbackUnitIso f).hom).app U
  have hSheaf : IsIso ((Scheme.Modules.pushforward f).map (nativePullbackUnitIso f).hom) :=
    Functor.map_isIso _ _
  let _ : IsIso β := (Scheme.Modules.Hom.isIso_iff_isIso_app.mp hSheaf) U
  let _ : IsIso (f.app U) := hf
  have hc : β ∘ α = fun a : Γ(X, U) ↦ (f.app U).hom a :=
    funext (nativeUnit_pullback_app_structural f U)
  have hcomp : Function.Bijective (β ∘ α) := hc.symm ▸ ConcreteCategory.bijective_of_isIso (f.app U)
  exact (ConcreteCategory.isIso_iff_bijective α).mpr
    ((Function.Bijective.of_comp_iff' (ConcreteCategory.bijective_of_isIso β) α).mp hcomp)

end
end EPIPaperI.CriticalNativeUnitPullbackStructural
