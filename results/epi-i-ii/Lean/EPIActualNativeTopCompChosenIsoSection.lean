import EPIActualNativeTopSquareModuleSection
noncomputable section
namespace EPI.ActualNativePulledFrameUnit
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
theorem actual_native_top_comp_chosen_iso_section
    {X Y Z : Scheme.{u}} (p : Y ⟶ X) (f : Z ⟶ Y) (ν : Z ⟶ X) (h : f≫p=ν)
    (M : X.Modules) (N : Z.Modules)
    (e : (pullback ν).obj M ≅ N) (E : (pullback f).obj ((pullback p).obj M) ≅ N)
    (hE : E=(pullbackComp f p).app M ≪≫ (pullbackCongr h).app M ≪≫ e)
    (s : Γ(M,⊤)) (t : Γ(N,⊤))
    (he : e.hom.app ⊤ (actualNativePullSection ν M ⊤ s)=t) :
    E.hom.app ⊤ (actualNativePullSection f ((pullback p).obj M) ⊤
      (actualNativePullSection p M ⊤ s))=t := by
  let e₁ := (pullbackComp f p).app M
  let e₂ := (pullbackCongr h).app M
  let s₀ := actualNativePullSection f ((pullback p).obj M) ⊤ (actualNativePullSection p M ⊤ s)
  have h₁ : e₁.hom.app ⊤ s₀ = actualNativePullSection (f≫p) M ⊤ s :=
    actual_native_pull_top_section_comp_hom p f M s
  have h₂ : e₂.hom.app ⊤ (actualNativePullSection (f≫p) M ⊤ s) = actualNativePullSection ν M ⊤ s :=
    actual_native_pull_top_section_congr h M s
  rw [hE]
  change e.hom.app ⊤ (e₂.hom.app ⊤ (e₁.hom.app ⊤ s₀)) = t
  exact (congrArg (e.hom.app ⊤).hom ((congrArg (e₂.hom.app ⊤).hom h₁).trans h₂)).trans he
end EPI.ActualNativePulledFrameUnit
