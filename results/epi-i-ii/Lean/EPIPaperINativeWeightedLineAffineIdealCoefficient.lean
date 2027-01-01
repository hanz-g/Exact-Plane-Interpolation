import BiranIINativeProjectionPureFrame
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.AlgebraicGeometry.IdealSheaf.Module

/-! Exact scalar criterion for the literal native ideal twist inclusion
on a specified actual affine frame. This works for arbitrary ideals;
no regular principal generator is assumed. The same frame coefficient
is used for every ideal power in the original finite-weight argument. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open MonoidalCategory AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenModuleFrame
open BiranII.NativeProjectionPureFrame
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u
variable {X : Scheme.{u}}

theorem actual_native_line_affine_ideal_coefficient_iff
    (J : X.IdealSheafData) (T : X.Modules) (W : X.affineOpens)
    (e : SheafOfModules.unit W.val.toScheme.ringCatSheaf ≅ T.restrict W.val.ι) :
    let ell := ambientCompatibleFrameSection T W.val e
    let p : T ⊗ J.sheaf ⟶ T := (T ◁ J.sheafι) ≫ (ρ_ T).hom
    ∀ a : Γ(X,W.val),
      (∃ y : Γ(T ⊗ J.sheaf,W.val), Scheme.Modules.Hom.app p W.val y = a • ell) ↔
        a ∈ J.ideal W := by
  let ell := ambientCompatibleFrameSection T W.val e
  let p : T ⊗ J.sheaf ⟶ T := (T ◁ J.sheafι) ≫ (ρ_ T).hom
  have hℓ := ambientCompatibleFrameSection_bijective T W.val e W.val le_rfl
  let q : W.val ⟶ W.val := homOfLE le_rfl
  have hq : q = 𝟙 W.val := Subsingleton.elim _ _
  have hRes : T.presheaf.map q.op ell = ell := by
    rw [hq,op_id]
    exact ConcreteCategory.congr_hom (T.presheaf.map_id (op W.val)) ell
  change Function.Bijective (fun a : Γ(X,W.val) => a • T.presheaf.map q.op ell) at hℓ
  rw [hRes] at hℓ
  let E : T ⊗ J.sheaf ≅ siteTensor T J.sheaf :=
    SheafOfModules.tensorUnderlyingIso (R := X.sheaf) T J.sheaf
  have hE : Function.Injective (Scheme.Modules.Hom.app E.hom W.val) :=
    (ConcreteCategory.bijective_of_isIso ((sectionsFunctor W.val).map E.hom)).injective
  have hread (b : Γ(J.sheaf,W.val)) :
      Scheme.Modules.Hom.app E.hom W.val (Scheme.Modules.tmulRight T b ell) =
        pureSection T J.sheaf W.val ell b :=
    Scheme.Modules.tensorUnderlyingIso_hom_app_tmulRight T b ell
  have hsurj : Function.Surjective (fun b : Γ(J.sheaf,W.val) =>
      Scheme.Modules.tmulRight T b ell) := by
    intro y
    obtain ⟨b,hb⟩ := (actual_native_pure_frame_section_bijective W.val T J.sheaf e).surjective
      (Scheme.Modules.Hom.app E.hom W.val y)
    exact ⟨b,hE ((hread b).trans hb)⟩
  let O : X.Modules := 𝟙_ X.Modules
  let i : J.sheaf ⟶ O := J.sheafι
  have hp (b : Γ(J.sheaf,W.val)) :
      Scheme.Modules.Hom.app p W.val (Scheme.Modules.tmulRight T b ell) =
        (show Γ(X,W.val) from Scheme.Modules.Hom.app i W.val b) • ell := by
    have ht := Scheme.Modules.whiskerLeft_app_tmulRight T i b ell
    exact (congrArg (fun v : Γ(T ⊗ O,W.val) => Scheme.Modules.Hom.app (ρ_ T).hom W.val v) ht).trans
      (Scheme.Modules.rightUnitor_hom_app_tmulRight T (Scheme.Modules.Hom.app i W.val b) ell)
  change ∀ a : Γ(X,W.val),
    (∃ y : Γ(T ⊗ J.sheaf,W.val), Scheme.Modules.Hom.app p W.val y = a • ell) ↔ a ∈ J.ideal W
  intro a
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨b,hb⟩ := hsurj y
    have he : (show Γ(X,W.val) from Scheme.Modules.Hom.app i W.val b) = a :=
      hℓ.injective ((hp b).symm.trans
        ((congrArg (Scheme.Modules.Hom.app p W.val) hb).trans hy))
    have hm : (show Γ(X,W.val) from Scheme.Modules.Hom.app i W.val b) ∈ J.ideal W :=
      (J.sections_eq_ideal W) ▸ (J.sheafι_app_mem W.val b)
    exact he ▸ hm
  · intro ha
    have ha' : a ∈ J.sections W.val := (J.sections_eq_ideal W).symm ▸ ha
    let b := J.sectionMk a ha'
    exact ⟨Scheme.Modules.tmulRight T b ell,(hp b).trans
      (congrArg (fun r : Γ(X,W.val) => r • ell) (J.sheafι_app_sectionMk a ha'))⟩

end
end EPIPaperI.ActualInitialWeightIdeals
