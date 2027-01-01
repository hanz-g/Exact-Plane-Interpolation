import BiranIINativeGenericPointModule
import BiranIINativeSubopenFrameIso
import EPIActualNativeNamedDualTensorIso
import EPIActualNativePullbackFrameAmbientSection
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono

/-! The genuine native adjunction unit into the generic-point direct
image is injective on sections of a cofinally framed actual line
on the same integral scheme. No arbitrary rational trivialization of
the whole line is chosen. The native pulled frame is the same section
and the actual structural germ at the generic point is injective. -/
namespace BiranII.NativeGenericPointLine
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualNativePullbackSections EPI.ActualPullbackOpenFrame
open EPI.ActualNativePulledFrameUnit EPI.ActualOpenDualFrame
open BiranII.NativeSubopenFrameIso BiranII.NativeGenericPointModule
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

private theorem actual_native_generic_pulled_frame_injective
    {X : Scheme.{u}} [IsIntegral X] (M : X.Modules) (U : X.Opens) [Nonempty U]
    (e : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ M.restrict U.ι) :
    Function.Injective (((pullbackPushforwardAdjunction (nativeGenericPointArrow X)).unit.app M).app U) := by
  let j := nativeGenericPointArrow X
  let P := (pullback j).obj M
  let V := j ⁻¹ᵁ U
  let s := ambientCompatibleFrameSection M U e
  let t := actualNativePullSection j M U s
  let a : Γ(X,U) → Γ(M,U) := fun r => r • s
  let b : Γ(Spec X.functionField,V) → Γ(P,V) := fun r => r • t
  let g := ((pullbackPushforwardAdjunction j).unit.app M).app U
  have ha : Function.Bijective a := native_frame_top_bijective M U e
  have hb : Function.Bijective b := by
    have h := native_frame_top_bijective P V (pullbackOpenFrame j U M e)
    rw [actual_pullback_open_frame_ambient_section j U M e] at h
    exact h
  have hRead (r : Γ(X,U)) : g (a r) = b (j.app U r) :=
    actualNativePullSection_mul j M U r s
  intro x y he
  obtain ⟨r,rfl⟩ := ha.surjective x
  obtain ⟨c,rfl⟩ := ha.surjective y
  apply congrArg a
  apply actual_native_generic_coeff_injective X U
  apply hb.injective
  exact (hRead r).symm.trans (he.trans (hRead c))

theorem actual_native_generic_line_unit_app_injective
    {X : Scheme.{u}} [IsIntegral X] (M : X.Modules) (hM : HasNativeCofinalFrames M)
    (U : X.Opens) :
    Function.Injective (((pullbackPushforwardAdjunction (nativeGenericPointArrow X)).unit.app M).app U) := by
  let N := (pushforward (nativeGenericPointArrow X)).obj ((pullback (nativeGenericPointArrow X)).obj M)
  let f : M ⟶ N := (pullbackPushforwardAdjunction (nativeGenericPointArrow X)).unit.app M
  intro s t h
  apply TopCat.Presheaf.IsSheaf.section_ext M.isSheaf
  intro x hx
  obtain ⟨V,hVU,hxV,⟨e⟩⟩ := hM U x hx
  let _ : Nonempty V := ⟨⟨x,hxV⟩⟩
  let i : V ⟶ U := homOfLE hVU
  refine ⟨V,hVU,hxV,?_⟩
  apply actual_native_generic_pulled_frame_injective M V e
  have hs := ConcreteCategory.congr_hom (f.mapPresheaf.naturality i.op) s
  have ht := ConcreteCategory.congr_hom (f.mapPresheaf.naturality i.op) t
  exact hs.trans ((congrArg (N.presheaf.map i.op).hom h).trans ht.symm)

theorem actual_native_generic_line_unit_mono
    {X : Scheme.{u}} [IsIntegral X] (M : X.Modules) (hM : HasNativeCofinalFrames M) :
    Mono ((pullbackPushforwardAdjunction (nativeGenericPointArrow X)).unit.app M) :=
  (SheafOfModules.forget _).mono_of_mono_map
    (PresheafOfModules.mono_of_injective fun {U} =>
      actual_native_generic_line_unit_app_injective M hM U.unop)

end
end BiranII.NativeGenericPointLine
