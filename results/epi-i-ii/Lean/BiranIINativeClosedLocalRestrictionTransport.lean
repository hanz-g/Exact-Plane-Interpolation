import BiranIINativeClosedLineSourceIso
import BiranIINativeCompositeRestrictionGlobalSections

/-! The actual native section restriction on a global closed vertical
component and its true schematic overlap is conjugate, by the canonical
pullback/iso maps, to the actual local attaching restriction. -/
namespace BiranII.NativeClosedLocalRestrictionTransport
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineSourceIso
open BiranII.NativeCompositeRestrictionGlobalSections BiranII.NativeIsoGroundGlobalSections
open BiranII.NativePushforwardGlobalSectionsCokernel
open EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

private def triangleTargetSectionsIso
    (k : Type u) [CommRing k] {X B R : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] [B.Over (Spec (CommRingCat.of k))]
    [R.Over (Spec (CommRingCat.of k))]
    (g : B ⟶ X) [g.IsOver (Spec (CommRingCat.of k))]
    (n : R ⟶ B) [n.IsOver (Spec (CommRingCat.of k))]
    (h : R ⟶ X) (hc : n ≫ g = h) (M : X.Modules) :
    Γ(nativePushPullLine h M,⊤) ≃ₗ[k] Γ(nativePushPullLine n ((pullback g).obj M),⊤) := by
  subst h
  exact nativeCompositeRestrictionTargetSectionsIso k g n M

private theorem triangleTargetSectionsIso_apply
    (k : Type u) [CommRing k] {X B R : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] [B.Over (Spec (CommRingCat.of k))]
    [R.Over (Spec (CommRingCat.of k))]
    (g : B ⟶ X) [g.IsOver (Spec (CommRingCat.of k))]
    (n : R ⟶ B) [n.IsOver (Spec (CommRingCat.of k))]
    (h : R ⟶ X) (hc : n ≫ g = h) (M : X.Modules)
    (s : Γ(nativePushPullLine g M,⊤)) :
    triangleTargetSectionsIso k g n h hc M
      ((nativePushPullLineRestrictionOfTriangle g n h hc M).app ⊤ s) =
    (nativePushPullLineUnit n ((pullback g).obj M)).app ⊤
      (nativeActualPushforwardGlobalSectionsEquiv k g ((pullback g).obj M) s) := by
  subst h
  exact actual_native_composite_restriction_global_sections_apply k g n M s

theorem actual_native_closed_local_restriction_transport
    (k : Type u) [CommRing k] {X B : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))]
    (I J : X.IdealSheafData) (eB : B ≅ J.subscheme)
    (K : B.IdealSheafData) (eR : K.subscheme ≅ (I ⊔ J).subscheme)
    (hTri : K.subschemeι ≫ eB.hom =
      eR.hom ≫ Scheme.IdealSheafData.inclusion (show J ≤ I ⊔ J from le_sup_right))
    (rB : B ⟶ Spec (CommRingCat.of k))
    (hGround : eB.hom ≫ J.subschemeι ≫ CategoryTheory.over X (Spec (CommRingCat.of k)) = rB)
    (M : X.Modules) (hM : HasNativeCofinalFrames M) (L : B.Modules)
    (eL : (pullback (eB.hom ≫ J.subschemeι)).obj M ≅ L) :
    let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
    ∃ (eSource : Γ(nativePushPullLine J.subschemeι M,⊤) ≃ₗ[k] Γ(L,⊤))
      (eTarget : Γ(nativePushPullLine (I ⊔ J).subschemeι M,⊤) ≃ₗ[k]
        Γ(nativePushPullLine K.subschemeι L,⊤)),
      ∀ s : Γ(nativePushPullLine J.subschemeι M,⊤),
        eTarget ((actualClosedLineRestriction (show J ≤ I ⊔ J from le_sup_right) M).app ⊤ s) =
        (nativePushPullLineUnit K.subschemeι L).app ⊤ (eSource s) := by
  intro overB
  let _ : B.Over (Spec (CommRingCat.of k)) := overB
  let g : B ⟶ X := eB.hom ≫ J.subschemeι
  let n : K.subscheme ⟶ B := K.subschemeι
  let f : (I ⊔ J).subscheme ⟶ J.subscheme := Scheme.IdealSheafData.inclusion le_sup_right
  let i := (I ⊔ J).subschemeι
  let h := eR.hom ≫ i
  have hf : f ≫ J.subschemeι = i := Scheme.IdealSheafData.inclusion_subschemeι le_sup_right
  have hn : n ≫ g = h := by
    change n ≫ eB.hom ≫ J.subschemeι = eR.hom ≫ i
    rw [← Category.assoc,hTri,Category.assoc,hf]
  let _ : g.IsOver (Spec (CommRingCat.of k)) :=
    ⟨(Category.assoc _ _ _).trans hGround⟩
  let _ : K.subscheme.Over (Spec (CommRingCat.of k)) := ⟨n ≫ rB⟩
  let _ : n.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  let A : B.Modules := (pullback g).obj M
  let ES₀ := nativeActualModuleIsoGroundSections k (nativeClosedLineIsoOfSourceIso eB J.subschemeι M)
  let ES₁ := nativeActualPushforwardGlobalSectionsEquiv k g A
  let ES₂ := nativeActualModuleIsoGroundSections k eL
  let ET₀ := nativeActualModuleIsoGroundSections k (nativeClosedLineIsoOfSourceIso eR i M)
  let ET₁ := triangleTargetSectionsIso k g n h hn M
  let ET₂ := nativeActualModuleIsoGroundSections k ((pushforward n).mapIso ((pullback n).mapIso eL))
  refine ⟨ES₀.trans (ES₁.trans ES₂),ET₀.trans (ET₁.trans ET₂),?_⟩
  intro s
  let t := ES₀ s
  have H := actual_native_closed_line_source_iso_square_of_cofinal J i f hf eB eR n hn M hM
  have h₀ : ET₀ ((actualClosedLineRestriction (show J ≤ I ⊔ J from le_sup_right) M).app ⊤ s) =
      (nativePushPullLineRestrictionOfTriangle g n h hn M).app ⊤ t := by
    have hh := congrArg (fun l : nativePushPullLine J.subschemeι M ⟶ nativePushPullLine h M =>
      l.app ⊤ s) H.symm
    change (nativeClosedLineIsoOfSourceIso eR i M).hom.app ⊤
        ((nativePushPullLineRestrictionOfTriangle J.subschemeι f i hf M).app ⊤ s) =
      (nativePushPullLineRestrictionOfTriangle g n h hn M).app ⊤
        ((nativeClosedLineIsoOfSourceIso eB J.subschemeι M).hom.app ⊤ s)
    simpa only [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply] using hh
  have h₁ : ET₁ ((nativePushPullLineRestrictionOfTriangle g n h hn M).app ⊤ t) =
      (nativePushPullLineUnit n A).app ⊤ (ES₁ t) :=
    triangleTargetSectionsIso_apply k g n h hn M t
  have h₂ : ET₂ ((nativePushPullLineUnit n A).app ⊤ (ES₁ t)) =
      (nativePushPullLineUnit n L).app ⊤ (ES₂ (ES₁ t)) := by
    have hNat := (pullbackPushforwardAdjunction n).unit.naturality eL.hom
    have hNat' : nativePushPullLineUnit n A ≫
        (pushforward n).map ((pullback n).map eL.hom) =
        eL.hom ≫ nativePushPullLineUnit n L := by
      simpa only [Functor.comp_map,Functor.id_map,nativePushPullLineUnit,A,g] using hNat.symm
    have hh := congrArg (fun l : A ⟶ nativePushPullLine n L => l.app ⊤ (ES₁ t)) hNat'
    change (((pushforward n).map ((pullback n).map eL.hom)).app ⊤
      ((nativePushPullLineUnit n A).app ⊤ (ES₁ t))) =
      (nativePushPullLineUnit n L).app ⊤ (eL.hom.app ⊤ (ES₁ t))
    simpa only [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply] using hh
  change ET₂ (ET₁ (ET₀ ((actualClosedLineRestriction (show J ≤ I ⊔ J from le_sup_right) M).app ⊤ s))) =
    (nativePushPullLineUnit n L).app ⊤ (ES₂ (ES₁ t))
  rw [h₀,h₁,h₂]

end
end BiranII.NativeClosedLocalRestrictionTransport
