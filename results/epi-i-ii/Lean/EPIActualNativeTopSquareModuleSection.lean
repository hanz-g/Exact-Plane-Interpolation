import EPIActualNativePulledFrameUnit

/-! Exact native top section through an actual commutative square and
a final map of the lower pulled-back module. The square comparison
is the literal composition of pullbackComp, pullbackCongr and the
second pullbackComp inverse, not a new independent iso. -/
noncomputable section
namespace EPI.ActualNativePulledFrameUnit
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_native_pull_top_section_comp_hom
    {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) (M : X.Modules) (s : Γ(M,⊤)) :
    ((pullbackComp g f).hom.app M).app ⊤
      (actualNativePullSection g ((pullback f).obj M) ⊤ (actualNativePullSection f M ⊤ s)) =
      actualNativePullSection (g≫f) M ⊤ s := by
  let E := (pullbackComp g f).app M
  let t := actualNativePullSection (g≫f) M ⊤ s
  have h : E.inv.app ⊤ t =
      actualNativePullSection g ((pullback f).obj M) ⊤ (actualNativePullSection f M ⊤ s) :=
    actualNativePullSection_comp f g M ⊤ s
  exact (congrArg (E.hom.app ⊤).hom h.symm).trans
    (congrArg (fun z : (pullback (g≫f)).obj M ⟶ (pullback (g≫f)).obj M => z.app ⊤ t) E.inv_hom_id)

theorem actual_native_pull_top_section_congr {X Y : Scheme.{u}} {f g : Y ⟶ X}
    (h : f=g) (M : X.Modules) (s : Γ(M,⊤)) :
    ((pullbackCongr h).hom.app M).app ⊤ (actualNativePullSection f M ⊤ s) =
      actualNativePullSection g M ⊤ s := by subst g; rfl

def actualNativeTopSquareModuleIso {X Y Z W : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (a : Z ⟶ W) (b : W ⟶ X) (h : g≫f=a≫b) (M : X.Modules) (N : W.Modules)
    (e : (pullback b).obj M ≅ N) :
    (pullback g).obj ((pullback f).obj M) ≅ (pullback a).obj N :=
  (pullbackComp g f).app M ≪≫ (pullbackCongr h).app M ≪≫
    ((pullbackComp a b).app M).symm ≪≫ (pullback a).mapIso e

theorem actual_native_top_square_module_iso_section
    {X Y Z W : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (a : Z ⟶ W) (b : W ⟶ X) (h : g≫f=a≫b) (M : X.Modules) (N : W.Modules)
    (e : (pullback b).obj M ≅ N) (s : Γ(M,⊤)) (t : Γ(N,⊤))
    (he : e.hom.app ⊤ (actualNativePullSection b M ⊤ s) = t) :
    (actualNativeTopSquareModuleIso f g a b h M N e).hom.app ⊤
      (actualNativePullSection g ((pullback f).obj M) ⊤ (actualNativePullSection f M ⊤ s)) =
      actualNativePullSection a N ⊤ t := by
  let e₁ := (pullbackComp g f).app M
  let e₂ := (pullbackCongr h).app M
  let e₃ := (pullbackComp a b).app M
  let e₄ := (pullback a).map e.hom
  let s₀ := actualNativePullSection g ((pullback f).obj M) ⊤ (actualNativePullSection f M ⊤ s)
  let s₁ := actualNativePullSection (g≫f) M ⊤ s
  let s₂ := actualNativePullSection (a≫b) M ⊤ s
  let s₃ := actualNativePullSection a ((pullback b).obj M) ⊤ (actualNativePullSection b M ⊤ s)
  have h₁ : e₁.hom.app ⊤ s₀ = s₁ := actual_native_pull_top_section_comp_hom f g M s
  have h₂ : e₂.hom.app ⊤ s₁ = s₂ := actual_native_pull_top_section_congr h M s
  have h₃ : e₃.inv.app ⊤ s₂ = s₃ := actualNativePullSection_comp b a M ⊤ s
  have h₄ : e₄.app ⊤ s₃ = actualNativePullSection a N ⊤ t :=
    (actual_native_pull_section_map a e.hom ⊤ (actualNativePullSection b M ⊤ s)).trans
      (congrArg (actualNativePullSection a N ⊤) he)
  change e₄.app ⊤ (e₃.inv.app ⊤ (e₂.hom.app ⊤ (e₁.hom.app ⊤ s₀))) = _
  exact (congrArg (e₄.app ⊤).hom
    ((congrArg (e₃.inv.app ⊤).hom ((congrArg (e₂.hom.app ⊤).hom h₁).trans h₂)).trans h₃)).trans h₄

end EPI.ActualNativePulledFrameUnit
