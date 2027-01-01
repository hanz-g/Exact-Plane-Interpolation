import EPIActualNativeOpenIdealPullUnitTrace
import EPIActualNativeAffineIdealTildeSectionTrace

/-! The actual open-ideal pullback iso on the true affine Spec of an
actual affine open reads the literal included ideal element. This
keeps the native section trace independent of Coble unfolding. -/
noncomputable section
namespace EPI.ActualNativeAffineOpenIdealTopRead
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativeAffineIdealTilde
open EPI.ActualNativeIdealOpenModuleRestriction EPI.ActualNativeOpenIdealPullUnitTrace
open EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {X : Scheme.{u}} (U : X.affineOpens) (I : X.IdealSheafData)
private abbrev R := Γ(X,U.val)
private abbrev J := I.ideal U
private abbrev f := U.property.fromSpec

theorem actual_native_affine_fromSpec_top_le :
    (⊤ : (Spec (R U)).Opens)≤(f U) ⁻¹ᵁ U.val :=
  U.property.fromSpec_preimage_self.ge

theorem actual_native_affine_fromSpec_top_read :
    (f U).appLE U.val ⊤ (actual_native_affine_fromSpec_top_le U) =
      (Scheme.ΓSpecIso (R U)).inv := by
  change U.property.fromSpec.appLE U.val ⊤ _=_
  rw [Scheme.Hom.appLE,U.property.fromSpec_app_self,Category.assoc,← Functor.map_comp]
  have h : (eqToHom U.property.fromSpec_preimage_self).op≫
      (homOfLE (actual_native_affine_fromSpec_top_le U)).op =
      𝟙 (op (⊤ : (Spec (R U)).Opens)) := Subsingleton.elim _ _
  rw [h]
  exact (congrArg (fun k : Γ(Spec (R U),⊤) ⟶ Γ(Spec (R U),⊤) =>
    (Scheme.ΓSpecIso (R U)).inv≫k) ((Spec (R U)).presheaf.map_id _)).trans
      (Category.comp_id _)

def actualNativeAffineIdealIncludedSection (x : J U I) : Γ(I.sheaf,U.val) :=
  I.sectionMk x.val (by rw [I.sections_eq_ideal U]; exact x.property)

theorem actual_native_affine_open_ideal_pull_top_read
    (hTop : (J U I).map (algebraMap (R U) Γ(Spec (R U),⊤)) =
      (I.comap (f U)).sections ⊤) (x : J U I) :
    let _ : IsOpenImmersion (f U) := IsAffineOpen.isOpenImmersion_fromSpec U.property
    (actualNativeOpenIdealPullbackIso I (f U)).hom.app ⊤
      (actualNativePullSectionLE (f U) I.sheaf U.val ⊤ (actual_native_affine_fromSpec_top_le U)
        (actualNativeAffineIdealIncludedSection U I x)) =
      actualSpecIdealTopSectionEquiv (I.comap (f U)) (J U I) hTop x := by
  let u := f U
  let _ : IsOpenImmersion u := IsAffineOpen.isOpenImmersion_fromSpec U.property
  let C := I.comap u
  let e := actualNativeOpenIdealPullbackIso I u
  let L := u ⁻¹ᵁ U.val
  let d : (⊤ : (Spec (R U)).Opens) ⟶ L := homOfLE (actual_native_affine_fromSpec_top_le U)
  let s := actualNativeAffineIdealIncludedSection U I x
  let z := actualNativePullSection u I.sheaf U.val s
  have h₀ : C.sheafι.app L (e.hom.app L z) =
      u.app U.val (I.sheafι.app U.val s) :=
    actual_native_open_ideal_pull_unit_included I u U.val s
  have h₁ := ConcreteCategory.congr_hom (e.hom.mapPresheaf.naturality d.op) z
  have h₂ := C.sheafι_app_map d (e.hom.app L z)
  have hRead := (congrArg (C.sheafι.app ⊤).hom h₁).trans
    (h₂.trans (congrArg ((Spec (R U)).presheaf.map d.op).hom h₀))
  let z₀ := actualSpecIdealTopSectionEquiv C (J U I) hTop x
  apply C.sheafι_app_injective ⊤
  have hx : I.sheafι.app U.val s=x.val := I.sheafι_app_sectionMk _ _
  have hRight : u.appLE U.val ⊤ (actual_native_affine_fromSpec_top_le U)
      (I.sheafι.app U.val s) = C.sheafι.app ⊤ z₀ :=
    (congrArg (u.appLE U.val ⊤ (actual_native_affine_fromSpec_top_le U)) hx).trans
      ((congrArg (fun a : Γ(X,U.val) ⟶ Γ(Spec (R U),⊤) => a x.val)
        (actual_native_affine_fromSpec_top_read U)).trans
        (actualSpecIdealTopSectionEquiv_include C (J U I) hTop x).symm)
  exact hRead.trans hRight

end EPI.ActualNativeAffineOpenIdealTopRead
