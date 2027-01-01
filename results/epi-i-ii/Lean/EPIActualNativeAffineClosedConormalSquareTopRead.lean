import EPIActualNativeAffineOpenIdealTopRead
import EPIActualNativeAffineClosedConormalSectionTrace
import EPIActualNativePullbackSquareLESection

/-! Read the actual native conormal comparison along a genuine
commuting affine closed square. The comparison is the literal
composition of native pullback isos, actual open-ideal iso, and
actual closed conormal tilde iso. No alternative model or section. -/
noncomputable section
namespace EPI.ActualNativeAffineClosedConormalSquareTopRead
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativeAffineOpenIdealTopRead EPI.ActualNativeAffineIdealTilde
open EPI.ActualNativeAffineClosedConormalTilde EPI.ActualNativeAffineClosedConormalSectionTrace
open EPI.ActualNativeIdealOpenModuleRestriction EPI.ActualNativePullbackSections EPI.ActualNativePulledFrameUnit
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {X Y : Scheme.{u}} (U : X.affineOpens) (I : X.IdealSheafData)
private abbrev R := Γ(X,U.val)
private abbrev J := I.ideal U
private abbrev Q := CommRingCat.of ((R U) ⧸ J U I)
private abbrev f := U.property.fromSpec
private abbrev q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J U I)))
private abbrev M : X.Modules := I.sheaf
variable (c : Y ⟶ X) (b : Spec (Q U I) ⟶ Y) (h : b≫c=q U I≫f U)
private abbrev W := c ⁻¹ᵁ U.val
private abbrev N : Y.Modules := (Scheme.Modules.pullback c).obj (M I)
variable (hTop : (J U I).map (algebraMap (R U) Γ(Spec (R U),⊤)) =
    (I.comap (f U)).sections ⊤)
variable (l : (⊤ : (Spec (Q U I)).Opens)≤b ⁻¹ᵁ W U c)

theorem actual_native_affine_closed_conormal_square_top_read (x : J U I) :
    let _ : IsOpenImmersion (f U) := IsAffineOpen.isOpenImmersion_fromSpec U.property
    ((pullbackComp b c).app (M I) ≪≫ (pullbackCongr h).app (M I) ≪≫
      ((pullbackComp (q U I) (f U)).app (M I)).symm ≪≫
      (Scheme.Modules.pullback (q U I)).mapIso (actualNativeOpenIdealPullbackIso I (f U)) ≪≫
      actualNativeAffineClosedConormalTildeIso (I.comap (f U)) (J U I) hTop).hom.app ⊤
        (actualNativePullSectionLE b (N I c) (W U c) ⊤ l
          (actualNativePullSection c (M I) U.val (actualNativeAffineIdealIncludedSection U I x))) =
      tilde.toOpen (ModuleCat.of (Q U I) (J U I).Cotangent) ⊤ ((J U I).toCotangent x) := by
  let u := f U
  let _ : IsOpenImmersion u := IsAffineOpen.isOpenImmersion_fromSpec U.property
  let C := I.comap u
  let E₀ := (pullbackComp b c).app (M I) ≪≫
    (pullbackCongr h).app (M I) ≪≫ ((pullbackComp (q U I) u).app (M I)).symm
  let E₁ := actualNativeOpenIdealPullbackIso I u
  let E₂ := actualNativeAffineClosedConormalTildeIso C (J U I) hTop
  let s := actualNativeAffineIdealIncludedSection U I x
  let k := actual_native_affine_fromSpec_top_le U
  let z := actualNativePullSectionLE u (M I) U.val ⊤ k s
  let a := actualNativePullSection c (M I) U.val s
  let a₀ := actualNativePullSectionLE c (M I) U.val (W U c) le_rfl s
  let b₀ := actualNativePullSectionLE b (N I c) (W U c) ⊤ l a
  have ha : a₀=a := actual_native_pull_section_LE_full_preimage c (M I) U.val s
  have hq : actualNativePullSectionLE (q U I) ((Scheme.Modules.pullback u).obj (M I))
      ⊤ ⊤ le_rfl z =
      actualNativePullSection (q U I) ((Scheme.Modules.pullback u).obj (M I)) ⊤ z :=
    actual_native_pull_section_LE_full_preimage (q U I)
      ((Scheme.Modules.pullback u).obj (M I)) ⊤ z
  have hSquare : E₀.hom.app ⊤
      (actualNativePullSectionLE b (N I c) (W U c) ⊤ l a₀) =
      actualNativePullSectionLE (q U I) ((Scheme.Modules.pullback u).obj (M I))
        ⊤ ⊤ le_rfl z :=
    actual_native_pullback_square_LE_section c b u (q U I) h (M I)
      U.val (W U c) ⊤ ⊤ le_rfl l k le_rfl s
  have h₀ : E₀.hom.app ⊤ b₀ =
      actualNativePullSection (q U I) ((Scheme.Modules.pullback u).obj (M I)) ⊤ z :=
    (congrArg (fun w => E₀.hom.app ⊤
      (actualNativePullSectionLE b (N I c) (W U c) ⊤ l w)) ha.symm).trans
      (hSquare.trans hq)
  let z₀ := actualSpecIdealTopSectionEquiv C (J U I) hTop x
  have h₁ : ((Scheme.Modules.pullback (q U I)).map E₁.hom).app ⊤
      (actualNativePullSection (q U I) ((Scheme.Modules.pullback u).obj (M I)) ⊤ z) =
      actualNativePullSection (q U I) C.sheaf ⊤ (E₁.hom.app ⊤ z) :=
    actual_native_pull_section_map (q U I) E₁.hom ⊤ z
  have h₂ : E₁.hom.app ⊤ z=z₀ :=
    actual_native_affine_open_ideal_pull_top_read U I hTop x
  have h₃ : E₂.hom.app ⊤ (actualNativePullSection (q U I) C.sheaf ⊤ z₀) =
      tilde.toOpen (ModuleCat.of (Q U I) (J U I).Cotangent) ⊤ ((J U I).toCotangent x) :=
    actual_native_affine_closed_conormal_unit_read C (J U I) hTop x
  change E₂.hom.app ⊤
    (((Scheme.Modules.pullback (q U I)).map E₁.hom).app ⊤ (E₀.hom.app ⊤ b₀))=_
  exact (congrArg (fun w => E₂.hom.app ⊤ w)
      ((congrArg (fun w => ((Scheme.Modules.pullback (q U I)).map E₁.hom).app ⊤ w) h₀).trans
        (h₁.trans (congrArg (actualNativePullSection (q U I) C.sheaf ⊤) h₂)))).trans h₃

end EPI.ActualNativeAffineClosedConormalSquareTopRead
