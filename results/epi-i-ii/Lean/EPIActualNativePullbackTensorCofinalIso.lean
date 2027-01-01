import EPIActualNativePullbackTensorCoverIso

/-! For any actual scheme morphism, including a genuine closed
immersion, cofinal native line frames of both factors give the
native site tensor pullback comparison. Its construction is the
actual frame-cocycle iso whose canonical local value was verified,
not a global monoidal-pullback axiom. -/
noncomputable section
namespace EPI.ActualSiteTensorSection
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_pullback_tensor_iso_of_cofinal_frames
    {X Y : Scheme.{u}} (f : X ⟶ Y) (M N : Y.Modules)
    (hM : HasNativeCofinalFrames M) (hN : HasNativeCofinalFrames N) :
    Nonempty ((pullback f).obj (siteTensor M N) ≅ siteTensor ((pullback f).obj M) ((pullback f).obj N)) := by
  classical
  have hx (x : X) : ∃ U : Y.Opens, f x ∈ U ∧
      Nonempty (O U.toScheme ≅ M.restrict U.ι) ∧
      Nonempty (O U.toScheme ≅ N.restrict U.ι) := by
    obtain ⟨V,hV,hy,⟨e⟩⟩ := hM ⊤ (f x) (Opens.mem_top (f x))
    obtain ⟨U,hU,hx,⟨d⟩⟩ := hN V (f x) hy
    exact ⟨U,hx,⟨restrictNativeFrame M (homOfLE hU) e⟩,⟨d⟩⟩
  choose C hC e d using hx
  have hCover : (⨆ i : X, f ⁻¹ᵁ C i) = (⊤ : X.Opens) := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x,hC x⟩
  exact ⟨actualNativePullbackTensorCoverIso f M N C
    (fun i => Classical.choice (e i)) (fun i => Classical.choice (d i)) hCover⟩

end EPI.ActualSiteTensorSection
