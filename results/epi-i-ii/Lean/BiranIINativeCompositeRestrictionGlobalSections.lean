import BiranIINativeIsoGroundGlobalSections
import BiranIINativeClosedLineDiagram

/-! Under the actual pushforward top-section identifications, the
ambient composite restriction is precisely the native local adjunction
unit, followed by the actual pullback-composition isomorphism. -/
namespace BiranII.NativeCompositeRestrictionGlobalSections
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeClosedLineDiagram BiranII.NativeIsoGroundGlobalSections
open BiranII.NativePushforwardGlobalSectionsCokernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

variable (k : Type u) [CommRing k] {X B R : Scheme.{u}}
variable [X.Over (Spec (CommRingCat.of k))] [B.Over (Spec (CommRingCat.of k))]
variable [R.Over (Spec (CommRingCat.of k))]
variable (g : B ⟶ X) [g.IsOver (Spec (CommRingCat.of k))]
variable (n : R ⟶ B) [n.IsOver (Spec (CommRingCat.of k))]
variable (M : X.Modules)

def nativeCompositeRestrictionTargetSectionsIso :
    Γ(nativePushPullLine (n ≫ g) M,⊤) ≃ₗ[k] Γ(nativePushPullLine n ((pullback g).obj M),⊤) :=
  (nativeActualPushforwardGlobalSectionsEquiv k (n ≫ g) ((pullback (n ≫ g)).obj M)).trans
    ((nativeActualModuleIsoGroundSections k ((pullbackComp n g).app M).symm).trans
      (nativeActualPushforwardGlobalSectionsEquiv k n ((pullback n).obj ((pullback g).obj M))).symm)

theorem actual_native_composite_restriction_global_sections_apply
    (s : Γ(nativePushPullLine g M,⊤)) :
    nativeCompositeRestrictionTargetSectionsIso k g n M
      ((nativePushPullLineCompositeRestriction g n M).app ⊤ s) =
    (nativePushPullLineUnit n ((pullback g).obj M)).app ⊤
      (nativeActualPushforwardGlobalSectionsEquiv k g ((pullback g).obj M) s) := by
  let A := (pullback g).obj M
  let C := (pullback (n ≫ g)).obj M
  let e := (pullbackComp n g).app M
  let u := (nativePushPullLineUnit n A).app ⊤ s
  have hEval : (nativePushPullLineCompositeRestriction g n M).app ⊤ s = e.hom.app ⊤ u := by
    simp only [nativePushPullLineCompositeRestriction,Scheme.Modules.Hom.comp_app,
      Scheme.Modules.pushforward_map_app,Scheme.Modules.pushforwardComp_hom_app_app]
    let h : Γ((pullback n).obj A,⊤) ⟶ Γ(C,⊤) := e.hom.app ⊤
    exact ConcreteCategory.congr_hom (Category.id_comp h) u
  change e.inv.app ⊤ ((nativePushPullLineCompositeRestriction g n M).app ⊤ s) = u
  rw [hEval]
  have he := congrArg (fun f : (pullback n).obj A ⟶ (pullback n).obj A => f.app ⊤ u) e.hom_inv_id
  exact (show e.inv.app ⊤ (e.hom.app ⊤ u) =
    (e.hom ≫ e.inv).app ⊤ u from rfl).trans (he.trans
      (show (𝟙 ((pullback n).obj A) : (pullback n).obj A ⟶ (pullback n).obj A).app ⊤ u = u from rfl))

end
end BiranII.NativeCompositeRestrictionGlobalSections
