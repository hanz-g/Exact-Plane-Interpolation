import EPIActualNativePullbackTensorCofinalIso

/-! One actual native tensor pullback iso reads the SAME pure local
frame for every pair of line frames. Index the already certified
frame-cocycle comparison by all actual pairs, rather than selecting
one pair per point. This fixes normalization for τ and cubic insertions. -/
noncomputable section
namespace EPI.ActualSiteTensorSection
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_pullback_tensor_iso_on_all_frames
    {X Y : Scheme.{u}} (f : X ⟶ Y) (M N : Y.Modules)
    (hM : HasNativeCofinalFrames M) (hN : HasNativeCofinalFrames N) :
    ∃ e : (pullback f).obj (siteTensor M N) ≅ siteTensor ((pullback f).obj M) ((pullback f).obj N),
      ∀ (U : Y.Opens) (a : O U.toScheme ≅ M.restrict U.ι)
        (b : O U.toScheme ≅ N.restrict U.ι) (V : X.Opens) (hV : V ≤ f ⁻¹ᵁ U) (r : Γ(X,V)),
      e.hom.app V
        (r • ((pullback f).obj (siteTensor M N)).presheaf.map (homOfLE hV).op
          (ambientCompatibleFrameSection ((pullback f).obj (siteTensor M N)) (f ⁻¹ᵁ U)
            (actualNativePullbackTensorSourceFrame f M N U a b))) =
      r • (siteTensor ((pullback f).obj M) ((pullback f).obj N)).presheaf.map (homOfLE hV).op
        (ambientCompatibleFrameSection (siteTensor ((pullback f).obj M) ((pullback f).obj N)) (f ⁻¹ᵁ U)
          (actualNativePullbackTensorTargetFrame f M N U a b)) := by
  let I := Σ U : Y.Opens, (O U.toScheme ≅ M.restrict U.ι) × (O U.toScheme ≅ N.restrict U.ι)
  let C : I → Y.Opens := Sigma.fst
  let e (i : I) : O (C i).toScheme ≅ M.restrict (C i).ι := i.2.1
  let d (i : I) : O (C i).toScheme ≅ N.restrict (C i).ι := i.2.2
  have hCover : (⨆ i : I, f ⁻¹ᵁ C i) = (⊤ : X.Opens) := by
    apply top_unique
    intro x _
    obtain ⟨V,hV,hy,⟨a⟩⟩ := hM ⊤ (f x) (Opens.mem_top (f x))
    obtain ⟨U,hU,hx,⟨b⟩⟩ := hN V (f x) hy
    let j : I := ⟨U,restrictNativeFrame M (homOfLE hU) a,b⟩
    exact Opens.mem_iSup.mpr ⟨j,hx⟩
  refine ⟨actualNativePullbackTensorCoverIso f M N C e d hCover,?_⟩
  intro U a b V hV r
  let j : I := ⟨U,a,b⟩
  exact actual_native_pullback_tensor_cover_iso_on_subopen f M N C e d hCover j V hV r

end EPI.ActualSiteTensorSection
