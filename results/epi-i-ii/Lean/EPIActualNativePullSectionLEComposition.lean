import EPIActualNativePullbackSections

/-! The actual pulled section on a literal smaller open is compatible
with original composition of arrows, including the real comparison
over an equality of arrows. The exact restricted modules are retained. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPI.ActualNativePullbackSections
universe u
variable {X Y Z : Scheme.{u}}

theorem actual_native_pull_section_LE_comp (f : Y ⟶ X) (g : Z ⟶ Y)
    (M : X.Modules) (U : X.Opens) (V : Y.Opens) (W : Z.Opens)
    (hV : V ≤ f ⁻¹ᵁ U) (hW : W ≤ g ⁻¹ᵁ V) (s : Γ(M,U)) :
    ((pullbackComp g f).inv.app M).app W
      (actualNativePullSectionLE (g ≫ f) M U W
        (hW.trans ((Opens.map g.base).map (homOfLE hV)).le) s) =
    actualNativePullSectionLE g ((pullback f).obj M) V W hW
      (actualNativePullSectionLE f M U V hV s) := by
  let V' := f ⁻¹ᵁ U
  let W' : Z.Opens := (g ≫ f) ⁻¹ᵁ U
  let k : W ⟶ W' := homOfLE (hW.trans ((Opens.map g.base).map (homOfLE hV)).le)
  let q := (pullbackComp g f).inv.app M
  let τ := actualNativePullSection (g ≫ f) M U s
  let T := (pullback g).obj ((pullback f).obj M)
  have hn : q.app W (((pullback (g ≫ f)).obj M).presheaf.map k.op τ) =
      T.presheaf.map k.op (q.app W' τ) :=
    ConcreteCategory.congr_hom (q.mapPresheaf.naturality k.op) τ
  have hc : q.app W' τ = actualNativePullSection g ((pullback f).obj M) V'
      (actualNativePullSection f M U s) :=
    actualNativePullSection_comp f g M U s
  exact hn.trans ((congrArg (T.presheaf.map k.op).hom hc).trans
    (actualNativePullSectionLE_restrict_target g ((pullback f).obj M) hV W hW
      (actualNativePullSection f M U s)).symm)

theorem actual_native_pull_section_LE_congr {f g : Y ⟶ X} (e : f = g)
    (M : X.Modules) (U : X.Opens) (V : Y.Opens)
    (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) (s : Γ(M,U)) :
    ((pullbackCongr e).hom.app M).app V (actualNativePullSectionLE f M U V hf s) =
      actualNativePullSectionLE g M U V hg s := by
  subst g
  rfl

end EPI.ActualNativePullbackSections
