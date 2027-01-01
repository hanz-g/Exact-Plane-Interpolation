import EPIActualNativeDenseFrame
import EPIActualNativeLineHomCancellationGlobal
import BiranIINativeSubopenFrameIso

/-! A nonzero map of line bundles on an integral scheme is a monomorphism.
The source and target are genuine locally framed sheaves of modules. -/
namespace EPI.ActualNormalConnecting
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame EPI.ActualNativeDenseFrame
open BiranII.NativeSubopenFrameIso
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X : Scheme.{u}} [IsIntegral X] {A B : X.Modules}

theorem frame_app_injective (hB : HasNativeCofinalFrames B) {f : A ⟶ B}
    (hf : f ≠ 0) (U : X.Opens) [Nonempty U]
    (a : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ A.restrict U.ι)
    (b : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ B.restrict U.ι) :
    Function.Injective (f.app U) := by
  let x := ambientCompatibleFrameSection A U a
  let y := ambientCompatibleFrameSection B U b
  obtain ⟨c,hc⟩ := (native_frame_top_bijective B U b).surjective (f.app U x)
  change c • y = f.app U x at hc
  have hn : c ≠ 0 := by
    intro h
    exact hf (native_hom_zero_of_frame_value hB U (Set.nonempty_coe_sort.mp ‹Nonempty U›)
      a f (hc.symm.trans (by rw [h,zero_smul])))
  intro s t h
  obtain ⟨r,rfl⟩ := (native_frame_top_bijective A U a).surjective s
  obtain ⟨w,rfl⟩ := (native_frame_top_bijective A U a).surjective t
  change f.app U (r • x) = f.app U (w • x) at h
  rw [f.app_smul,f.app_smul,← hc,← mul_smul,← mul_smul] at h
  exact congrArg (fun r : Γ(X,U) => r • x)
    (mul_right_cancel₀ hn ((native_frame_top_bijective B U b).injective h))

theorem line_app_injective (hA : HasNativeCofinalFrames A) (hB : HasNativeCofinalFrames B)
    {f : A ⟶ B} (hf : f ≠ 0) (U : X.Opens) : Function.Injective (f.app U) := by
  intro s t h
  apply TopCat.Presheaf.IsSheaf.section_ext A.isSheaf
  intro x hx
  obtain ⟨W,hWU,hxW,⟨a⟩⟩ := hA U x hx
  obtain ⟨V,hVW,hxV,⟨b⟩⟩ := hB W x hxW
  let _ : Nonempty V := ⟨⟨x,hxV⟩⟩
  let i : V ⟶ U := homOfLE (hVW.trans hWU)
  refine ⟨V,hVW.trans hWU,hxV,?_⟩
  apply frame_app_injective hB hf V (native_restricted_frame_iso A W a V hVW) b
  have hs := ConcreteCategory.congr_hom (f.mapPresheaf.naturality i.op) s
  have ht := ConcreteCategory.congr_hom (f.mapPresheaf.naturality i.op) t
  exact hs.trans ((congrArg (B.presheaf.map i.op).hom h).trans ht.symm)

theorem line_mono (hA : HasNativeCofinalFrames A) (hB : HasNativeCofinalFrames B)
    {f : A ⟶ B} (hf : f ≠ 0) : Mono f :=
  (SheafOfModules.forget _).mono_of_mono_map
    (PresheafOfModules.mono_of_injective fun {U} =>
      line_app_injective hA hB hf U.unop)

end
end EPI.ActualNormalConnecting
