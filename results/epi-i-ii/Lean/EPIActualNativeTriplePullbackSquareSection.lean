import EPIActualNativePullSectionLEComposition

/-! Literal six-arrow square of the two native triple pullbacks,
with independently chosen smaller opens on all intermediate schemes.
This is the exact parenthesized comparison used by original W→old Γ.
Compute the actual native pulled section on the common smaller open. -/
noncomputable section
namespace EPI.ActualNativePullbackSections
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_native_pull_section_LE_comp_hom
    {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (M : X.Modules) (U : X.Opens) (V : Y.Opens) (W : Z.Opens)
    (hV : V ≤ f ⁻¹ᵁ U) (hW : W ≤ g ⁻¹ᵁ V) (s : Γ(M,U)) :
    ((pullbackComp g f).hom.app M).app W
      (actualNativePullSectionLE g ((pullback f).obj M) V W hW
        (actualNativePullSectionLE f M U V hV s)) =
      actualNativePullSectionLE (g≫f) M U W (hW.trans ((Opens.map g.base).map (homOfLE hV)).le) s := by
  let z := actualNativePullSectionLE (g≫f) M U W (hW.trans ((Opens.map g.base).map (homOfLE hV)).le) s
  let e := (pullbackComp g f).app M
  have h := actual_native_pull_section_LE_comp f g M U V W hV hW s
  exact (congrArg (e.hom.app W).hom h.symm).trans
    (congrArg (fun m : (pullback (g≫f)).obj M ⟶ (pullback (g≫f)).obj M => m.app W z) e.inv_hom_id)

def nativeTriplePullbackSquareIso
    {X A B C D W : Scheme.{u}}
    (p : A ⟶ X) (i : B ⟶ A) (w : W ⟶ B)
    (j : C ⟶ X) (a : D ⟶ C) (g : W ⟶ D)
    (h : (w≫i)≫p=(g≫a)≫j) (M : X.Modules) :
    (pullback w).obj ((pullback i).obj ((pullback p).obj M)) ≅
      (pullback g).obj ((pullback a).obj ((pullback j).obj M)) :=
  (pullbackComp w i).app ((pullback p).obj M) ≪≫
    ((pullbackComp (w≫i) p) ≪≫ pullbackCongr h).app M ≪≫
    ((pullbackComp (g≫a) j).app M).symm ≪≫
    ((pullbackComp g a).app ((pullback j).obj M)).symm

theorem actual_native_triple_pullback_square_LE_section
    {X A B C D W : Scheme.{u}}
    (p : A ⟶ X) (i : B ⟶ A) (w : W ⟶ B)
    (j : C ⟶ X) (a : D ⟶ C) (g : W ⟶ D)
    (h : (w≫i)≫p=(g≫a)≫j) (M : X.Modules)
    (U : X.Opens) (U₁ : A.Opens) (U₂ : B.Opens)
    (V₁ : C.Opens) (V₂ : D.Opens) (T : W.Opens)
    (hu₁ : U₁ ≤ p ⁻¹ᵁ U) (hu₂ : U₂ ≤ i ⁻¹ᵁ U₁) (hu₃ : T ≤ w ⁻¹ᵁ U₂)
    (hv₁ : V₁ ≤ j ⁻¹ᵁ U) (hv₂ : V₂ ≤ a ⁻¹ᵁ V₁) (hv₃ : T ≤ g ⁻¹ᵁ V₂)
    (s : Γ(M,U)) :
    (nativeTriplePullbackSquareIso p i w j a g h M).hom.app T
      (actualNativePullSectionLE w ((pullback i).obj ((pullback p).obj M)) U₂ T hu₃
        (actualNativePullSectionLE i ((pullback p).obj M) U₁ U₂ hu₂
          (actualNativePullSectionLE p M U U₁ hu₁ s))) =
      actualNativePullSectionLE g ((pullback a).obj ((pullback j).obj M)) V₂ T hv₃
        (actualNativePullSectionLE a ((pullback j).obj M) V₁ V₂ hv₂
          (actualNativePullSectionLE j M U V₁ hv₁ s)) := by
  let P := (pullback p).obj M
  let Q := (pullback j).obj M
  let hu : T ≤ (w≫i) ⁻¹ᵁ U₁ := hu₃.trans ((Opens.map w.base).map (homOfLE hu₂)).le
  let hv : T ≤ (g≫a) ⁻¹ᵁ V₁ := hv₃.trans ((Opens.map g.base).map (homOfLE hv₂)).le
  let hU : T ≤ ((w≫i)≫p) ⁻¹ᵁ U := hu.trans ((Opens.map (w≫i).base).map (homOfLE hu₁)).le
  let hV : T ≤ ((g≫a)≫j) ⁻¹ᵁ U := hv.trans ((Opens.map (g≫a).base).map (homOfLE hv₁)).le
  let e₁ := (pullbackComp w i).app P
  let e₂ := (pullbackComp (w≫i) p).app M
  let e₃ := (pullbackCongr h).app M
  let e₄ := (pullbackComp (g≫a) j).app M
  let e₅ := (pullbackComp g a).app Q
  let s₀ := actualNativePullSectionLE p M U U₁ hu₁ s
  let t₀ := actualNativePullSectionLE j M U V₁ hv₁ s
  let s₁ := actualNativePullSectionLE w ((pullback i).obj P) U₂ T hu₃
       (actualNativePullSectionLE i P U₁ U₂ hu₂ s₀)
  let s₂ := actualNativePullSectionLE (w≫i) P U₁ T hu s₀
  let s₃ := actualNativePullSectionLE ((w≫i)≫p) M U T hU s
  let s₄ := actualNativePullSectionLE ((g≫a)≫j) M U T hV s
  let s₅ := actualNativePullSectionLE (g≫a) Q V₁ T hv t₀
  let s₆ := actualNativePullSectionLE g ((pullback a).obj Q) V₂ T hv₃
       (actualNativePullSectionLE a Q V₁ V₂ hv₂ t₀)
  have h₁ : e₁.hom.app T s₁ = s₂ := actual_native_pull_section_LE_comp_hom i w P U₁ U₂ T hu₂ hu₃ s₀
  have h₂ : e₂.hom.app T s₂ = s₃ := actual_native_pull_section_LE_comp_hom p (w≫i) M U U₁ T hu₁ hu s
  have h₃ : e₃.hom.app T s₃ = s₄ := actual_native_pull_section_LE_congr h M U T hU hV s
  have h₄ : e₄.inv.app T s₄ = s₅ := actual_native_pull_section_LE_comp j (g≫a) M U V₁ T hv₁ hv s
  have h₅ : e₅.inv.app T s₅ = s₆ := actual_native_pull_section_LE_comp a g Q V₁ V₂ T hv₂ hv₃ t₀
  change e₅.inv.app T (e₄.inv.app T (e₃.hom.app T (e₂.hom.app T (e₁.hom.app T s₁)))) = s₆
  exact (congrArg (e₅.inv.app T).hom
    ((congrArg (e₄.inv.app T).hom ((congrArg (e₃.hom.app T).hom
      ((congrArg (e₂.hom.app T).hom h₁).trans h₂)).trans h₃)).trans h₄)).trans h₅

end EPI.ActualNativePullbackSections
