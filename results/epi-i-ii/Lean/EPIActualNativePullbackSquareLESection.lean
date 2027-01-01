import EPIActualNativeTriplePullbackSquareSection

/-! Actual native two-arrow square on a smaller open, using the
literal pullbackComp/Congr/pullbackComp inverse comparison. -/
noncomputable section
namespace EPI.ActualNativePullbackSections
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_native_pullback_square_LE_section
    {X Y Z W : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (b : W ⟶ X) (a : Z ⟶ W) (h : g≫f=a≫b) (M : X.Modules)
    (U : X.Opens) (V : Y.Opens) (V' : W.Opens) (T : Z.Opens)
    (hV : V ≤ f ⁻¹ᵁ U) (hT : T ≤ g ⁻¹ᵁ V)
    (hV' : V' ≤ b ⁻¹ᵁ U) (hT' : T ≤ a ⁻¹ᵁ V')
    (s : Γ(M,U)) :
    ((pullbackComp g f).app M ≪≫ (pullbackCongr h).app M ≪≫
      ((pullbackComp a b).app M).symm).hom.app T
      (actualNativePullSectionLE g ((pullback f).obj M) V T hT
        (actualNativePullSectionLE f M U V hV s)) =
      actualNativePullSectionLE a ((pullback b).obj M) V' T hT'
        (actualNativePullSectionLE b M U V' hV' s) := by
  let e₁ := (pullbackComp g f).app M
  let e₂ := (pullbackCongr h).app M
  let e₃ := (pullbackComp a b).app M
  let l := hT.trans ((Opens.map g.base).map (homOfLE hV)).le
  let r := hT'.trans ((Opens.map a.base).map (homOfLE hV')).le
  let s₀ := actualNativePullSectionLE g ((pullback f).obj M) V T hT
        (actualNativePullSectionLE f M U V hV s)
  let s₁ := actualNativePullSectionLE (g≫f) M U T l s
  let s₂ := actualNativePullSectionLE (a≫b) M U T r s
  have h₁ : e₁.hom.app T s₀ = s₁ := actual_native_pull_section_LE_comp_hom f g M U V T hV hT s
  have h₂ : e₂.hom.app T s₁ = s₂ := actual_native_pull_section_LE_congr h M U T l r s
  have h₃ := actual_native_pull_section_LE_comp b a M U V' T hV' hT' s
  change e₃.inv.app T (e₂.hom.app T (e₁.hom.app T s₀)) = _
  exact (congrArg (e₃.inv.app T).hom ((congrArg (e₂.hom.app T).hom h₁).trans h₂)).trans h₃

theorem actual_native_pull_section_LE_full_preimage
    {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules) (U : X.Opens) (s : Γ(M,U)) :
    actualNativePullSectionLE f M U (f ⁻¹ᵁ U) le_rfl s = actualNativePullSection f M U s := by
  let T := f ⁻¹ᵁ U
  let u : T ⟶ T := homOfLE le_rfl
  let P := (pullback f).obj M
  have hu : u = 𝟙 T := Subsingleton.elim _ _
  change P.presheaf.map u.op (actualNativePullSection f M U s) = _
  rw [hu,op_id]
  exact ConcreteCategory.congr_hom (P.presheaf.map_id (op T)) _

end EPI.ActualNativePullbackSections
