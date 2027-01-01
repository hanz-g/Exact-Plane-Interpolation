import BiranIINativeWeightedLineDirectImage
import BiranIINativeClosedIdealLineExact
import BiranIINativeIsoGroundGlobalSections

/-! Finite native sections of a weighted pullback line from actual
structure direct-image iso and finite sections of the actual base line.
No proper-cohomology import. The actual native ideal inclusion provides
the injection, not a surrogate finite-dimensional space. -/
namespace BiranII.NativeWeightedPullbackFiniteSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport EPI.ActualSiteTensorSection
open BiranII.NativeIdealDirectImage BiranII.NativeProjectionFormulaArrow
open BiranII.NativeProjectionFormulaFramed BiranII.NativeClosedIdealLineExact
open BiranII.NativeIdealLineMultiplication BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeIsoGroundGlobalSections
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
def actualNativePullbackGlobalSectionsEquivOfStructureImage
    (k : Type u) [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of k))]
    (p : X ⟶ Y) [p.IsOver (Spec (CommRingCat.of k))]
    (D : Y.Modules) (hD : HasNativeCofinalFrames D)
    (_hη : IsIso (nativeStructureDirectImage p)) :
    Γ((Scheme.Modules.pullback p).obj D,⊤) ≃ₗ[k] Γ(D,⊤) := by
  let eη : O Y ≅ (pushforward p).obj (O X) :=
    @asIso _ _ _ _ (nativeStructureDirectImage p) _hη
  let A := (Scheme.Modules.pullback p).obj D
  let φ := nativeProjectionFormulaArrow p D (O X)
  let _ : IsIso φ := actual_native_projection_formula_isIso p D (O X) hD
  let e : D ≅ (pushforward p).obj A :=
    (TauCeti.SheafOfModules.tensorProductUnitIsoRight Y.sheaf D).symm ≪≫
      TauCeti.SheafOfModules.tensorProductCongrRight Y.sheaf (M := D)
        eη ≪≫ asIso φ ≪≫
      (pushforward p).mapIso (TauCeti.SheafOfModules.tensorProductUnitIsoRight X.sheaf A)
  exact (nativeActualPushforwardGlobalSectionsEquiv k p A).symm.trans
    (nativeActualModuleIsoGroundSections k e.symm)

theorem actual_native_weighted_pullback_global_sections_inject
    (k : Type u) [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of k))]
    (p : X ⟶ Y) [p.IsOver (Spec (CommRingCat.of k))]
    (D : Y.Modules) (hD : HasNativeCofinalFrames D)
    (hη : IsIso (nativeStructureDirectImage p))
    (I : X.IdealSheafData) (L : X.Modules)
    (eL : L ≅ siteTensor ((Scheme.Modules.pullback p).obj D) I.sheaf) :
    ∃ f : Γ(L,⊤) →ₗ[k] Γ(D,⊤), Function.Injective f := by
  let A := (Scheme.Modules.pullback p).obj D
  have hA := pullback_hasNativeCofinalFrames p D hD
  obtain ⟨_hz,hS⟩ := actual_native_closed_ideal_line_shortExact I A hA
  let f : siteTensor A I.sheaf ⟶ A := nativeIdealLineMultiplication I A
  let _ : Mono f := hS.mono_f
  let T : X.Modules ⥤ _ := SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))
  let _ : PreservesFiniteLimits T :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))))
  have hf : Function.Injective (f.app ⊤) :=
    (ModuleCat.mono_iff_injective (T.map f)).mp inferInstance
  let e := actualNativePullbackGlobalSectionsEquivOfStructureImage k p D hD hη
  let e₀ := nativeActualModuleIsoGroundSections k eL
  let g : Γ(L,⊤) →ₗ[k] Γ(D,⊤) :=
    e.toLinearMap.comp ((nativeActualGroundSectionsMap k f).comp e₀.toLinearMap)
  exact ⟨g,e.injective.comp (hf.comp e₀.injective)⟩

theorem actual_native_weighted_pullback_global_sections_finite
    (k : Type u) [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of k))]
    (p : X ⟶ Y) [p.IsOver (Spec (CommRingCat.of k))]
    (D : Y.Modules) (hD : HasNativeCofinalFrames D)
    (hη : IsIso (nativeStructureDirectImage p))
    (I : X.IdealSheafData) (L : X.Modules)
    (eL : L ≅ siteTensor ((Scheme.Modules.pullback p).obj D) I.sheaf)
    (hFinite : Module.Finite k Γ(D,⊤)) :
    Module.Finite k Γ(L,⊤) := by
  let _ : Module.Finite k Γ(D,⊤) := hFinite
  obtain ⟨f,hf⟩ := actual_native_weighted_pullback_global_sections_inject k p D hD hη I L eL
  exact Module.Finite.of_injective f hf

end
end BiranII.NativeWeightedPullbackFiniteSections
