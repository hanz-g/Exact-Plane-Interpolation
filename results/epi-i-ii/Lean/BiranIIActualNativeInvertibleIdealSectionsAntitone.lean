import BiranIINativeClosedIdealLineExact
import BiranIINativePushforwardGlobalSectionsCokernel
import EPIThickeningCentralDivisor
import TauCeti.AlgebraicGeometry.LineBundle.Dual

/-! The native monotonicity needed for the square case of Paper II
Theorem A. A higher ordinary thick point uses the smaller literal ideal
sheaf. Tensoring its inclusion with the same invertible base line
preserves monomorphisms by the official line tensor equivalence.
No rank or geometric adjacent exactness is assumed. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules MonoidalCategory
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualSiteTensorSection
open BiranII.NativeClosedIdealLineExact BiranII.NativeIdealLineMultiplication
open BiranII.NativePushforwardGlobalSectionsCokernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

private theorem actual_native_mono_ground_sections
    {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {A B : X.Modules} (f : A ⟶ B) [Mono f] :
    Function.Injective (nativeActualGroundSectionsMap k f) := by
  let T : X.Modules ⥤ _ := SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))
  let _ : PreservesFiniteLimits T :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))))
  exact (ModuleCat.mono_iff_injective (T.map f)).mp inferInstance

theorem actual_native_invertible_ideal_sections_antitone
    {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (D : InvertibleSheaf X) [Module.Finite k Γ(D.obj,⊤)]
    (I J : X.IdealSheafData) (h : I ≤ J) :
    Module.Finite k Γ(siteTensor D.obj I.sheaf,⊤) ∧
      Module.Finite k Γ(siteTensor D.obj J.sheaf,⊤) ∧
      Module.finrank k Γ(siteTensor D.obj I.sheaf,⊤) ≤
        Module.finrank k Γ(siteTensor D.obj J.sheaf,⊤) := by
  let g : I.sheaf ⟶ J.sheaf := I.sheafHomOfLE h
  let _ : Mono g := inferInstanceAs (Mono (I.sheafHomOfLE h))
  have hTensor : Mono (g ▷ D.obj) := (D.tensorRightDualEquivalence).inverse.map_mono g
  let eI : D.obj ⊗ I.sheaf ≅ siteTensor D.obj I.sheaf := D.obj.tensorUnderlyingIso I.sheaf
  let eJ : D.obj ⊗ J.sheaf ≅ siteTensor D.obj J.sheaf := D.obj.tensorUnderlyingIso J.sheaf
  let bI : D.obj ⊗ I.sheaf ≅ I.sheaf ⊗ D.obj := β_ D.obj I.sheaf
  let bJ : J.sheaf ⊗ D.obj ≅ D.obj ⊗ J.sheaf := β_ J.sheaf D.obj
  let f : siteTensor D.obj I.sheaf ⟶ siteTensor D.obj J.sheaf :=
    eI.inv ≫ bI.hom ≫ (g ▷ D.obj) ≫ bJ.hom ≫ eJ.hom
  have h₁ : Mono eI.inv := inferInstance
  have h₂ : Mono bI.hom := inferInstance
  have h₃ : Mono bJ.hom := inferInstance
  have h₄ : Mono eJ.hom := inferInstance
  let _ : Mono f := mono_comp' h₁ (mono_comp' h₂ (mono_comp' hTensor (mono_comp' h₃ h₄)))
  obtain ⟨_,hExact⟩ := actual_native_closed_ideal_line_shortExact J D.obj
    (EPI.ExtRow.Thickening.frames_line D)
  let _ : Mono (nativeIdealLineMultiplication J D.obj) := hExact.mono_f
  let _ : Module.Finite k Γ(siteTensor D.obj J.sheaf,⊤) :=
    Module.Finite.of_injective (nativeActualGroundSectionsMap k (nativeIdealLineMultiplication J D.obj))
      (actual_native_mono_ground_sections (nativeIdealLineMultiplication J D.obj))
  have hf : Function.Injective (nativeActualGroundSectionsMap k f) :=
    actual_native_mono_ground_sections f
  exact ⟨Module.Finite.of_injective (nativeActualGroundSectionsMap k f) hf,
    inferInstance,LinearMap.finrank_le_finrank_of_injective hf⟩

end
end BiranII.JointOrdinary
