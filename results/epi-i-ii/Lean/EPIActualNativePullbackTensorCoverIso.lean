import EPIActualNativePullbackTensorPairFrameTransition
import EPISchemeNativeCoverFrameCocycleIso

/-! Glue the actual comparison between pulling back the native site
tensor and tensoring the actual pulled factors. The source and target
frames use the identical native pullback, pure tensor and overlap
maps. Only the opens needed to cover the actual source are required.
This is an actual global module iso with its local frame readback,
not an assumption of a monoidal pullback functor. -/
noncomputable section
namespace EPI.ActualSiteTensorSection
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.SchemeNativeCoverFrameCocycle
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (M N : Y.Modules)
  {ι : Type u} (C : ι → Y.Opens)
  (e : ∀ i, O (C i).toScheme ≅ M.restrict (C i).ι)
  (d : ∀ i, O (C i).toScheme ≅ N.restrict (C i).ι)
private abbrev U (i : ι) := f ⁻¹ᵁ C i
private abbrev A := (pullback f).obj (siteTensor M N)
private abbrev B := siteTensor ((pullback f).obj M) ((pullback f).obj N)

private def sourceFrames : NativeCoverFrames (U f C) (A f M N) where
  frame i := ambientCompatibleFrameSection (A f M N) (U f C i)
    (actualNativePullbackTensorSourceFrame f M N (C i) (e i) (d i))
  basis i V hV := ambientCompatibleFrameSection_bijective (A f M N) (U f C i)
    (actualNativePullbackTensorSourceFrame f M N (C i) (e i) (d i)) V hV

private def targetFrames : NativeCoverFrames (U f C) (B f M N) where
  frame i := ambientCompatibleFrameSection (B f M N) (U f C i)
    (actualNativePullbackTensorTargetFrame f M N (C i) (e i) (d i))
  basis i V hV := ambientCompatibleFrameSection_bijective (B f M N) (U f C i)
    (actualNativePullbackTensorTargetFrame f M N (C i) (e i) (d i)) V hV

private theorem sameTransitions : SameNativeFrameTransitions
    (sourceFrames f M N C e d) (targetFrames f M N C e d) := by
  intro i j
  let H := C i ⊓ C j
  obtain ⟨a,ha⟩ := (ambientCompatibleFrameSection_bijective M (C i) (e i) H inf_le_left).surjective
    (M.presheaf.map (homOfLE (inf_le_right : H ≤ C j)).op (ambientCompatibleFrameSection M (C j) (e j)))
  obtain ⟨b,hb⟩ := (ambientCompatibleFrameSection_bijective N (C i) (d i) H inf_le_left).surjective
    (N.presheaf.map (homOfLE (inf_le_right : H ≤ C j)).op (ambientCompatibleFrameSection N (C j) (d j)))
  have h := actual_native_pulled_tensor_frame_transitions_agree f M N (C i) (C j) H
    inf_le_left inf_le_right (e i) (d i) (e j) (d j) a b ha.symm hb.symm
  exact ⟨f.app H (a*b),h.1,h.2⟩

def actualNativePullbackTensorCoverIso
    (hCover : (⨆ i, U f C i) = ⊤) : A f M N ≅ B f M N :=
  globalFrameIso (sourceFrames f M N C e d) (targetFrames f M N C e d)
    hCover (sameTransitions f M N C e d)

theorem actual_native_pullback_tensor_cover_iso_on_subopen
    (hCover : (⨆ i, U f C i) = ⊤) (i : ι) (V : X.Opens) (hV : V ≤ U f C i)
    (r : Γ(X,V)) :
    (actualNativePullbackTensorCoverIso f M N C e d hCover).hom.app V
        (r • (A f M N).presheaf.map (homOfLE hV).op
          (ambientCompatibleFrameSection (A f M N) (U f C i)
            (actualNativePullbackTensorSourceFrame f M N (C i) (e i) (d i)))) =
      r • (B f M N).presheaf.map (homOfLE hV).op
        (ambientCompatibleFrameSection (B f M N) (U f C i)
          (actualNativePullbackTensorTargetFrame f M N (C i) (e i) (d i))) :=
  globalFrameIso_on_chart (sourceFrames f M N C e d) (targetFrames f M N C e d)
    hCover (sameTransitions f M N C e d) i V hV r

end EPI.ActualSiteTensorSection
