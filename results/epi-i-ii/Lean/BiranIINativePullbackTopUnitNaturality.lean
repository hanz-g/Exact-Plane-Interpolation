import EPIActualNativePullbackSections

/-! Naturality on genuine global sections of the scheme-module
adjunction. A native module iso commutes with the actual pulled
global section on precisely the same scheme arrow. -/
namespace BiranII.NativePullbackTopUnitNaturality
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_pullback_top_unit_naturality
    {X Y : Scheme.{u}} (f : Y ⟶ X) {M N : X.Modules} (g : M ⟶ N)
    (s : Γ(M,⊤)) :
    ((pullback f).map g).app ⊤
      (((pullbackPushforwardAdjunction f).unit.app M).app ⊤ s) =
      ((pullbackPushforwardAdjunction f).unit.app N).app ⊤ (g.app ⊤ s) := by
  let A := pullbackPushforwardAdjunction f
  have h := A.unit.naturality g
  have hv := congrArg (fun t : M ⟶ (pushforward f).obj ((pullback f).obj N) => t.app ⊤ s) h
  exact hv.symm

theorem actual_native_pullback_top_unit_comp
    {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) (M : X.Modules) (s : Γ(M,⊤)) :
    ((pullbackComp g f).hom.app M).app ⊤
      (((pullbackPushforwardAdjunction g).unit.app ((pullback f).obj M)).app ⊤
        (((pullbackPushforwardAdjunction f).unit.app M).app ⊤ s)) =
        ((pullbackPushforwardAdjunction (g ≫ f)).unit.app M).app ⊤ s := by
  let e := (pullbackComp g f).app M
  have h := EPI.ActualNativePullbackSections.actualNativePullSection_comp f g M (⊤ : X.Opens) s
  change e.inv.app ⊤ (((pullbackPushforwardAdjunction (g ≫ f)).unit.app M).app ⊤ s) =
    ((pullbackPushforwardAdjunction g).unit.app ((pullback f).obj M)).app ⊤
      (((pullbackPushforwardAdjunction f).unit.app M).app ⊤ s) at h
  rw [← h]
  let z := ((pullbackPushforwardAdjunction (g ≫ f)).unit.app M).app ⊤ s
  exact congrArg (fun t : (pullback (g ≫ f)).obj M ⟶ (pullback (g ≫ f)).obj M =>
    t.app ⊤ z) e.inv_hom_id

theorem actual_native_pullback_top_unit_congr
    {X Y : Scheme.{u}} {f g : Y ⟶ X} (h : f = g) (M : X.Modules) (s : Γ(M,⊤)) :
    ((pullbackCongr h).hom.app M).app ⊤
      (((pullbackPushforwardAdjunction f).unit.app M).app ⊤ s) =
        ((pullbackPushforwardAdjunction g).unit.app M).app ⊤ s := by
  subst g
  simp [pullbackCongr]

end
end BiranII.NativePullbackTopUnitNaturality
