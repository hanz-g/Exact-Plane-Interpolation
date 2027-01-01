import BiranIINativeSelectedClosedLineLinearEqualizer
import BiranIINativeIsoGroundGlobalSections

/-! Compare the literal module on the selected central closed component
with the literal module on its original local selected blowup, using the
actual scheme-iso and the equality of the two arrows to the second family.
No abstract choice of a line with the same dimension is used. -/
namespace BiranII.NativeSelectedComponentLineSections
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeClosedLineDiagram BiranII.NativeIsoGroundGlobalSections
open BiranII.NativePushforwardGlobalSectionsCokernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

variable {B C Z W X I : Scheme.{u}}
variable (e : B ≅ C) (j : C ⟶ Z) (a : Z ⟶ W) (h : W ⟶ X)
variable (g : B ⟶ I) (i : I ⟶ X)

def nativeSelectedComponentPullbackIso
    (hAmbient : e.hom ≫ j ≫ a ≫ h = g ≫ i) (N : X.Modules) :
    (pullback e.hom).obj ((pullback j).obj ((pullback a).obj ((pullback h).obj N))) ≅
      (pullback g).obj ((pullback i).obj N) :=
  (pullback e.hom).mapIso
    ((pullback j).mapIso ((pullbackComp a h).app N) ≪≫
      (pullbackComp j (a ≫ h)).app N) ≪≫
    (pullbackComp e.hom (j ≫ a ≫ h)).app N ≪≫
    eqToIso (congrArg (fun f : B ⟶ X => (pullback f).obj N) hAmbient) ≪≫
    ((pullbackComp g i).app N).symm

variable (k : Type u) [CommRing k] (rZ : Z ⟶ Spec (CommRingCat.of k)) (rB : B ⟶ Spec (CommRingCat.of k))

def nativeSelectedComponentGroundSectionsIso
    (hAmbient : e.hom ≫ j ≫ a ≫ h = g ≫ i)
    (hGround : e.hom ≫ j ≫ rZ = rB) (N : X.Modules) :
    let _ : Z.Over (Spec (CommRingCat.of k)) := ⟨rZ⟩
    let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
    Γ(nativePushPullLine j ((pullback a).obj ((pullback h).obj N)),⊤) ≃ₗ[k]
      Γ((pullback g).obj ((pullback i).obj N),⊤) := by
  intro ovZ ovB
  let _ : Z.Over (Spec (CommRingCat.of k)) := ovZ
  let _ : B.Over (Spec (CommRingCat.of k)) := ovB
  let _ : C.Over (Spec (CommRingCat.of k)) := ⟨j ≫ rZ⟩
  let _ : j.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  let _ : e.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hGround⟩
  let Msel := (pullback a).obj ((pullback h).obj N)
  let Mclosed := (pullback j).obj Msel
  exact (nativeActualPushforwardGlobalSectionsEquiv k j Mclosed).trans
    ((nativeActualIsoPullbackGroundSections k e Mclosed).trans
      (nativeActualModuleIsoGroundSections k (nativeSelectedComponentPullbackIso e j a h g i hAmbient N)))

theorem actual_native_selected_component_ground_sections_apply
    (hAmbient : e.hom ≫ j ≫ a ≫ h = g ≫ i)
    (hGround : e.hom ≫ j ≫ rZ = rB) (N : X.Modules)
    (s : Γ(nativePushPullLine j ((pullback a).obj ((pullback h).obj N)),⊤)) :
    let Mclosed := (pullback j).obj ((pullback a).obj ((pullback h).obj N))
    nativeSelectedComponentGroundSectionsIso e j a h g i k rZ rB hAmbient hGround N s =
      (nativeSelectedComponentPullbackIso e j a h g i hAmbient N).hom.app ⊤
        (((pullbackPushforwardAdjunction e.hom).unit.app Mclosed).app ⊤ s) := rfl

end
end BiranII.NativeSelectedComponentLineSections
