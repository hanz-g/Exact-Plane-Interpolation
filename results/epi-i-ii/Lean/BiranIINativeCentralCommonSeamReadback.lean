import BiranIINativeClosedLineDiagram
import BiranIINativePullbackTopUnitNaturality

/-! Read both actual component restrictions in ONE common ambient seam
module. The resulting equality is the actual central matching condition,
not a choice of separate unidentified vector-space targets. -/
namespace BiranII.NativeCentralCommonSeamReadback
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativePullbackSections BiranII.NativeClosedLineDiagram
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def nativeTriangleRestrictionAmbientIso {X B R : Scheme.{u}}
    (g : B ⟶ X) (j : R ⟶ B) (h : R ⟶ X) (hTri : j ≫ g = h) (M : X.Modules) :
    (pullback j).obj ((pullback g).obj M) ≅ (pullback h).obj M :=
  (pullbackComp j g).app M ≪≫ (pullbackCongr hTri).app M

theorem actual_native_triangle_restriction_top_in_ambient
    {X B R : Scheme.{u}} (g : B ⟶ X) (j : R ⟶ B) (h : R ⟶ X)
    (hTri : j ≫ g = h) (M : X.Modules) (s : Γ(nativePushPullLine g M,⊤)) :
    (nativePushPullLineRestrictionOfTriangle g j h hTri M).app ⊤ s =
      (nativeTriangleRestrictionAmbientIso g j h hTri M).hom.app ⊤
        (actualNativePullSection j ((pullback g).obj M) ⊤ s) := by
  subst h
  let A := (pullback g).obj M
  let C := (pullback (j ≫ g)).obj M
  let e := (pullbackComp j g).app M
  let u := actualNativePullSection j A ⊤ s
  have hEval : (nativePushPullLineCompositeRestriction g j M).app ⊤ s = e.hom.app ⊤ u := by
    simp only [nativePushPullLineCompositeRestriction,Scheme.Modules.Hom.comp_app,
      Scheme.Modules.pushforward_map_app,Scheme.Modules.pushforwardComp_hom_app_app]
    let l : Γ((pullback j).obj A,⊤) ⟶ Γ(C,⊤) := e.hom.app ⊤
    exact ConcreteCategory.congr_hom (Category.id_comp l) u
  change (nativePushPullLineCompositeRestriction g j M).app ⊤ s =
    ((pullbackCongr (rfl : j ≫ g = j ≫ g)).app M).hom.app ⊤ (e.hom.app ⊤ u)
  rw [hEval]
  simp [pullbackCongr]

def nativeClosedRestrictionAmbientIso {X : Scheme.{u}} {I J : X.IdealSheafData}
    (h : I ≤ J) (M : X.Modules) :
    (pullback (Scheme.IdealSheafData.inclusion h)).obj ((pullback I.subschemeι).obj M) ≅
      (pullback J.subschemeι).obj M :=
  nativeTriangleRestrictionAmbientIso I.subschemeι (Scheme.IdealSheafData.inclusion h)
    J.subschemeι (Scheme.IdealSheafData.inclusion_subschemeι h) M

theorem actual_native_closed_restriction_top_in_ambient
    {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J) (M : X.Modules)
    (s : Γ(nativePushPullLine I.subschemeι M,⊤)) :
    (actualClosedLineRestriction h M).app ⊤ s =
      (nativeClosedRestrictionAmbientIso h M).hom.app ⊤
        (actualNativePullSection (Scheme.IdealSheafData.inclusion h)
          ((pullback I.subschemeι).obj M) ⊤ s) :=
  actual_native_triangle_restriction_top_in_ambient I.subschemeι
    (Scheme.IdealSheafData.inclusion h) J.subschemeι
    (Scheme.IdealSheafData.inclusion_subschemeι h) M s

theorem actual_native_central_common_seam_readback
    {X : Scheme.{u}} (I J : X.IdealSheafData) (M : X.Modules)
    (x : Γ(nativePushPullLine I.subschemeι M,⊤))
    (y : Γ(nativePushPullLine J.subschemeι M,⊤)) :
    (actualClosedLineRestriction (show I ≤ I ⊔ J from le_sup_left) M).app ⊤ x =
      (actualClosedLineRestriction (show J ≤ I ⊔ J from le_sup_right) M).app ⊤ y ↔
    (nativeClosedRestrictionAmbientIso (show I ≤ I ⊔ J from le_sup_left) M).hom.app ⊤
      (actualNativePullSection (Scheme.IdealSheafData.inclusion (show I ≤ I ⊔ J from le_sup_left))
        ((pullback I.subschemeι).obj M) ⊤ x) =
    (nativeClosedRestrictionAmbientIso (show J ≤ I ⊔ J from le_sup_right) M).hom.app ⊤
      (actualNativePullSection (Scheme.IdealSheafData.inclusion (show J ≤ I ⊔ J from le_sup_right))
        ((pullback J.subschemeι).obj M) ⊤ y) := by
  rw [actual_native_closed_restriction_top_in_ambient,actual_native_closed_restriction_top_in_ambient]
  exact Iff.rfl

end
end BiranII.NativeCentralCommonSeamReadback
