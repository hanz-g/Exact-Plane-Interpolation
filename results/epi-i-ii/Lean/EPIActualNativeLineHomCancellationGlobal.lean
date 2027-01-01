import EPIActualNativeLineHomCancellation
import EPISchemeNativeCoverFrameCocycleIso

/-! Actual named site tensor cancellation in the native O-module of
local linear Hom, for three cofinally framed original modules.
The iso is glued from the same local Hom frames, not a derived
monoidal closed axiom or an alternate section space. -/
noncomputable section
namespace EPI.ActualNativeLineHomCancellation
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.SchemeNativeCoverFrameCocycle
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem native_unit_has_cofinal_frames {X : Scheme.{u}} : HasNativeCofinalFrames (SheafOfModules.unit X.ringCatSheaf : X.Modules) := by
  intro U x hx
  exact ⟨U,le_rfl,hx,⟨(EPI.ActualPullbackOpenFrame.pullbackUnitIso U.ι).symm ≪≫
    ((restrictFunctorIsoPullback U.ι).app (O X)).symm⟩⟩

variable {X : Scheme.{u}} (A B L : X.Modules)
variable {ι : Type u} (C : ι → X.Opens)
variable (a : ∀ i, O (C i).toScheme ≅ A.restrict (C i).ι)
variable (b : ∀ i, O (C i).toScheme ≅ B.restrict (C i).ι)
variable (d : ∀ i, O (C i).toScheme ≅ L.restrict (C i).ι)

private def plainFrames : NativeCoverFrames C (nativeLinearHomModuleSheaf A B) where
  frame i := nativeLinearHomFrameSection A B (C i) (a i) (b i)
  basis i U hU := native_linearHom_frame_section_is_basis A B (C i) (a i) (b i) U hU

private def tensorFrames : NativeCoverFrames C (nativeLinearHomModuleSheaf (siteTensor A L) (siteTensor B L)) where
  frame i := actualNativeTensorHomFrameSection A B L (C i) (a i) (b i) (d i)
  basis i U hU :=
    native_linearHom_frame_section_is_basis (siteTensor A L) (siteTensor B L) (C i)
      (actualNativeOpenTensorPairFrame A L (C i) (a i) (d i))
      (actualNativeOpenTensorPairFrame B L (C i) (b i) (d i)) U hU

private theorem sameFrames :
    SameNativeFrameTransitions (plainFrames A B C a b) (tensorFrames A B L C a b d) := by
  intro i j
  exact native_Hom_tensor_same_line_frame_transition A B L
    (inf_le_left : C i ⊓ C j ≤ C i) (inf_le_right : C i ⊓ C j ≤ C j)
    (a i) (a j) (b i) (b j) (d i) (d j)

def actualNativeHomTensorCancellationCoverIso (hC : (⨆ i, C i) = ⊤) :
    nativeLinearHomModuleSheaf A B ≅ nativeLinearHomModuleSheaf (siteTensor A L) (siteTensor B L) :=
  globalFrameIso (plainFrames A B C a b) (tensorFrames A B L C a b d) hC
    (sameFrames A B L C a b d)

theorem actual_native_Hom_tensor_cancellation_cover_value
    (hC : (⨆ i, C i) = ⊤) (i : ι) (U : X.Opens) (hU : U ≤ C i) (r : Γ(X,U)) :
    (actualNativeHomTensorCancellationCoverIso A B L C a b d hC).hom.app U
      (r • (nativeLinearHomModuleSheaf A B).presheaf.map (homOfLE hU).op
        (nativeLinearHomFrameSection A B (C i) (a i) (b i))) =
      r • (nativeLinearHomModuleSheaf (siteTensor A L) (siteTensor B L)).presheaf.map (homOfLE hU).op
        (actualNativeTensorHomFrameSection A B L (C i) (a i) (b i) (d i)) :=
  globalFrameIso_on_chart (plainFrames A B C a b) (tensorFrames A B L C a b d) hC
    (sameFrames A B L C a b d) i U hU r

theorem actual_native_Hom_tensor_cancellation_of_cofinal_frames
    (hA : HasNativeCofinalFrames A) (hB : HasNativeCofinalFrames B) (hL : HasNativeCofinalFrames L) :
    Nonempty (nativeLinearHomModuleSheaf (siteTensor A L) (siteTensor B L) ≅ nativeLinearHomModuleSheaf A B) := by
  classical
  have h (x : X) : ∃ U : X.Opens, x ∈ U ∧
      Nonempty (O U.toScheme ≅ A.restrict U.ι) ∧ Nonempty (O U.toScheme ≅ B.restrict U.ι) ∧
      Nonempty (O U.toScheme ≅ L.restrict U.ι) := by
    obtain ⟨U,hU,hxU,⟨e⟩⟩ := hA ⊤ x (Opens.mem_top x)
    obtain ⟨V,hVU,hxV,⟨f⟩⟩ := hB U x hxU
    obtain ⟨W,hWV,hxW,⟨g⟩⟩ := hL V x hxV
    exact ⟨W,hxW,⟨restrictNativeFrame A (homOfLE (hWV.trans hVU)) e⟩,
      ⟨restrictNativeFrame B (homOfLE hWV) f⟩,⟨g⟩⟩
  choose U hx e f g using h
  have hCov : (⨆ x : X, U x) = ⊤ := top_unique (fun x _ => Opens.mem_iSup.mpr ⟨x,hx x⟩)
  exact ⟨(actualNativeHomTensorCancellationCoverIso A B L U
    (fun i => Classical.choice (e i)) (fun i => Classical.choice (f i))
    (fun i => Classical.choice (g i)) hCov).symm⟩

end EPI.ActualNativeLineHomCancellation
