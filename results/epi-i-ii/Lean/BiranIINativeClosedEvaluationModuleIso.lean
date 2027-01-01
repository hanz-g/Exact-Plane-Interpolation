import BiranIINativeClosedLineDiagram
import BiranIINativeIsoGroundGlobalSections
import BiranIINativeLinearKernelCokernelSquare

/-! The literal closed evaluation is natural under a module isomorphism
on the same native base scheme. The actual adjunction unit and the
actual ground scalar actions give one commutative k-linear square.
Kernel, range and cokernel are transported by this very square. -/
namespace BiranII.NativeClosedEvaluationModuleIso
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeClosedLineDiagram
open BiranII.NativeIsoGroundGlobalSections BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeLinearKernelCokernelSquare
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def nativePushPullLineModuleIso {X Y : Scheme.{u}} (j : Y ⟶ X)
    {M N : X.Modules} (e : M ≅ N) :
    nativePushPullLine j M ≅ nativePushPullLine j N :=
  ((Scheme.Modules.pullback j) ⋙ (Scheme.Modules.pushforward j)).mapIso e

theorem actual_native_closed_evaluation_module_iso_square
    (k : Type u) [CommRing k] {X Y : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    (j : Y ⟶ X) {M N : X.Modules} (e : M ≅ N) (x : Γ(M,⊤)) :
    nativeActualModuleIsoGroundSections k (nativePushPullLineModuleIso j e)
        (nativeActualGroundSectionsMap k (nativePushPullLineUnit j M) x) =
      nativeActualGroundSectionsMap k (nativePushPullLineUnit j N)
        (nativeActualModuleIsoGroundSections k e x) := by
  have hNat : e.hom ≫ nativePushPullLineUnit j N =
      nativePushPullLineUnit j M ≫ (nativePushPullLineModuleIso j e).hom :=
    (pullbackPushforwardAdjunction j).unit.naturality e.hom
  have hVal := congrArg (fun f : M ⟶ nativePushPullLine j N => f.app ⊤ x) hNat
  change (nativePushPullLineModuleIso j e).hom.app ⊤ ((nativePushPullLineUnit j M).app ⊤ x) =
    (nativePushPullLineUnit j N).app ⊤ (e.hom.app ⊤ x)
  simpa only [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply] using hVal.symm

theorem actual_native_closed_evaluation_module_iso_defects
    (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    (K : X.IdealSheafData) {M N : X.Modules} (e : M ≅ N) :
    let f := nativeActualGroundSectionsMap k (nativePushPullLineUnit K.subschemeι M)
    let g := nativeActualGroundSectionsMap k (nativePushPullLineUnit K.subschemeι N)
    Nonempty (LinearMap.ker f ≃ₗ[k] LinearMap.ker g) ∧
    Nonempty (LinearMap.range f ≃ₗ[k] LinearMap.range g) ∧
    Nonempty ((Γ(nativePushPullLine K.subschemeι M,⊤) ⧸ LinearMap.range f) ≃ₗ[k]
      (Γ(nativePushPullLine K.subschemeι N,⊤) ⧸ LinearMap.range g)) := by
  intro f g
  let a := nativeActualModuleIsoGroundSections k e
  let b := nativeActualModuleIsoGroundSections k (nativePushPullLineModuleIso K.subschemeι e)
  have hSq (x : Γ(M,⊤)) : b (f x) = g (a x) :=
    actual_native_closed_evaluation_module_iso_square k K.subschemeι e x
  have hRange : (LinearMap.range f).map b.toLinearMap = LinearMap.range g := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨a x,(hSq x).symm⟩
    · rintro ⟨x,rfl⟩
      refine ⟨f (a.symm x),⟨a.symm x,rfl⟩,?_⟩
      change b (f (a.symm x)) = g x
      rw [hSq,a.apply_symm_apply]
  exact ⟨⟨nativeLinearKernelEquivOfSquare f g a b hSq⟩,
    ⟨(b.submoduleMap (LinearMap.range f)).trans (LinearEquiv.ofEq _ _ hRange)⟩,
    ⟨Submodule.Quotient.equiv (LinearMap.range f) (LinearMap.range g) b hRange⟩⟩

end
end BiranII.NativeClosedEvaluationModuleIso
