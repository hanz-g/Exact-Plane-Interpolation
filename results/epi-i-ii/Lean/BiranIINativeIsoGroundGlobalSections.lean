import BiranIINativeIsoUniversalQuotientLift
import BiranIINativePushforwardGlobalSectionsCokernel

/-! Base-linear global sections of the same native module iso and
same true scheme iso. In the pullback case the comparison on sections
is precisely the actual adjunction unit, not a chosen vector-space iso. -/
namespace BiranII.NativeIsoGroundGlobalSections
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeIsoUniversalQuotientLift BiranII.NativePushforwardGlobalSectionsCokernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def nativeActualModuleIsoGroundSections
    (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    {M N : X.Modules} (e : M ≅ N) : Γ(M,⊤) ≃ₗ[k] Γ(N,⊤) := by
  let f := nativeActualGroundSectionsMap k e.hom
  let g := nativeActualGroundSectionsMap k e.inv
  have hf : Function.LeftInverse g f := by
    intro x
    have h := congrArg (fun t : M ⟶ M => t.app ⊤ x) e.hom_inv_id
    change e.inv.app ⊤ (e.hom.app ⊤ x) = x
    simpa only [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,Scheme.Modules.Hom.id_app,
      ConcreteCategory.id_apply] using h
  have hg : Function.RightInverse g f := by
    intro x
    have h := congrArg (fun t : N ⟶ N => t.app ⊤ x) e.inv_hom_id
    change e.hom.app ⊤ (e.inv.app ⊤ x) = x
    simpa only [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,Scheme.Modules.Hom.id_app,
      ConcreteCategory.id_apply] using h
  exact LinearEquiv.ofBijective f ⟨hf.injective,hg.surjective⟩

theorem actual_native_module_iso_ground_sections_apply
    (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    {M N : X.Modules} (e : M ≅ N) (s : Γ(M,⊤)) :
    nativeActualModuleIsoGroundSections k e s = e.hom.app ⊤ s := rfl

def nativeActualIsoPullbackGroundSections
    (k : Type u) [CommRing k] {X Y : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of k))]
    (e : X ≅ Y) [e.hom.IsOver (Spec (CommRingCat.of k))]
    (M : Y.Modules) : Γ(M,⊤) ≃ₗ[k] Γ((pullback e.hom).obj M,⊤) :=
  (nativeActualModuleIsoGroundSections k (nativeActualIsoPushPullUnit e M)).trans
    (nativeActualPushforwardGlobalSectionsEquiv k e.hom ((pullback e.hom).obj M))

theorem actual_native_iso_pullback_ground_sections_apply
    (k : Type u) [CommRing k] {X Y : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of k))]
    (e : X ≅ Y) [e.hom.IsOver (Spec (CommRingCat.of k))]
    (M : Y.Modules) (s : Γ(M,⊤)) :
    nativeActualIsoPullbackGroundSections k e M s =
      ((pullbackPushforwardAdjunction e.hom).unit.app M).app ⊤ s := rfl

end
end BiranII.NativeIsoGroundGlobalSections
