import EPIActualNativePullbackSections

/-! Read the existing scheme-module pullback adjunction on native
sections, the literal open restriction comparison and the canonical
structure module unit. No new pullback functor or geometric premise. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativePullbackSections EPI.ActualPullbackOpenFrame
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPI.ActualNativePulledFrameUnit
universe u
variable {X Y : Scheme.{u}}
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_pull_section_map (f : Y ⟶ X) {M N : X.Modules} (m : M ⟶ N)
    (U : X.Opens) (s : Γ(M,U)) :
    ((pullback f).map m).app (f ⁻¹ᵁ U) (actualNativePullSection f M U s) =
      actualNativePullSection f N U (m.app U s) :=
  (congrArg (fun k : M ⟶ (pushforward f).obj ((pullback f).obj N) => k.app U s)
    ((pullbackPushforwardAdjunction f).unit.naturality m)).symm

theorem actual_native_open_restrict_to_pullback_on_unit
    (f : Y ⟶ X) [IsOpenImmersion f] (M : X.Modules) (U : X.Opens) (s : Γ(M,U)) :
    ((restrictFunctorIsoPullback f).hom.app M).app (f ⁻¹ᵁ U)
      (((restrictAdjunction f).unit.app M).app U s) =
    actualNativePullSection f M U s :=
  congrArg (fun k : M ⟶ (pushforward f).obj ((pullback f).obj M) => k.app U s)
    (Adjunction.unit_leftAdjointUniq_hom_app (restrictAdjunction f) (pullbackPushforwardAdjunction f) M)

theorem actual_native_pullback_unit_inverse_on_one (f : Y ⟶ X) :
    (pullbackUnitIso f).inv.app ⊤ (1 : Γ(Y,⊤)) =
      actualNativePullSection f (O X) ⊤ (1 : Γ(X,⊤)) := by
  let B : Y.Modules := (pullback f).obj (O X)
  let e : B ≅ O Y := pullbackUnitIso f
  let A := pullbackPushforwardAdjunction f
  let _ : (SheafOfModules.pushforward.{u} (F := Opens.map f.base) f.toRingCatSheafHom).IsRightAdjoint :=
    A.isRightAdjoint
  let ζ : O X ⟶ (pushforward f).obj (O Y) :=
    SheafOfModules.unitToPushforwardObjUnit (F := Opens.map f.base) f.toRingCatSheafHom
  have hA : A.homEquiv _ _ e.hom = ζ := by
    change A.homEquiv _ _ (pullbackUnitIso f).hom = ζ
    rw [pullbackUnitIso_hom]
    exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      (F := Opens.map f.base) f.toRingCatSheafHom
  have hU : A.unit.app (O X) ≫ (pushforward f).map e.hom = ζ :=
    (A.homEquiv_unit (O X) (O Y) e.hom).symm.trans hA
  let r : Γ(B,⊤) := actualNativePullSection f (O X) ⊤ (1 : Γ(X,⊤))
  have hz : ζ.app ⊤ (1 : Γ(X,⊤)) = (1 : Γ(Y,⊤)) := map_one (f.appTop).hom
  have he : e.hom.app ⊤ r = (1 : Γ(Y,⊤)) :=
    (congrArg (fun k : O X ⟶ (pushforward f).obj (O Y) => k.app ⊤ (1 : Γ(X,⊤))) hU).trans hz
  have hi : e.inv.app ⊤ (e.hom.app ⊤ r) = r :=
    congrArg (fun k : B ⟶ B => k.app ⊤ r) e.hom_inv_id
  exact (congrArg (e.inv.app ⊤).hom he).symm.trans hi

end EPI.ActualNativePulledFrameUnit
