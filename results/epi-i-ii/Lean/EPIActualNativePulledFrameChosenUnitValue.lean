import EPIActualNativePulledFrameUnit
import EPIActualOpenModuleCompatibleBasis

/-! Compute the value at one of pullback of a unit map, and identify
the already selected native open frame with the actual pulled section
along the open inclusion. No substitute frame or comparison is chosen. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativePullbackSections EPI.ActualPullbackOpenFrame EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPI.ActualNativePulledFrameUnit
universe u
variable {X Y : Scheme.{u}}
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_pulled_unit_map_value_at_one (f : Y ⟶ X) (M : X.Modules) (u : O X ⟶ M) :
    ((pullbackUnitIso f).inv ≫ (pullback f).map u).app ⊤ (1 : Γ(Y,⊤)) =
      actualNativePullSection f M ⊤ (u.app ⊤ (1 : Γ(X,⊤))) := by
  change ((pullback f).map u).app ⊤ ((pullbackUnitIso f).inv.app ⊤ (1 : Γ(Y,⊤))) = _
  exact (congrArg (((pullback f).map u).app ⊤).hom (actual_native_pullback_unit_inverse_on_one f)).trans
    (actual_native_pull_section_map f u ⊤ (1 : Γ(X,⊤)))

theorem actual_open_ι_pulled_section_value_of_chosen_frame
    (M : X.Modules) (U : X.Opens) (e : O U.toScheme ≅ M.restrict U.ι)
    (h : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U) :
    ((restrictFunctorIsoPullback U.ι).hom.app M).app ⊤ (e.hom.app ⊤ (1 : Γ(U.toScheme,⊤))) =
      actualNativePullSectionLE U.ι M U ⊤ h (ambientCompatibleFrameSection M U e) := by
  let R := M.restrict U.ι
  let U' := U.ι ⁻¹ᵁ U
  let i : (⊤ : U.toScheme.Opens) ⟶ U' := homOfLE h
  let q := (restrictFunctorIsoPullback U.ι).hom.app M
  let s := ambientCompatibleFrameSection M U e
  let a : Γ(R,U') := ((restrictAdjunction U.ι).unit.app M).app U s
  have hs : q.app U' a = actualNativePullSection U.ι M U s :=
    actual_native_open_restrict_to_pullback_on_unit U.ι M U s
  have hr : R.presheaf.map i.op a = restrictedBasisSection M U s := by
    let j : (U.ι ''ᵁ U') ⟶ U := homOfLE (U.ι.image_preimage_le U)
    let k : (U.ι ''ᵁ (⊤ : U.toScheme.Opens)) ⟶ U := homOfLE (U.ι_image_le ⊤)
    change M.presheaf.map (U.ι.opensFunctor.map i).op (M.presheaf.map j.op s) =
      M.presheaf.map k.op s
    have hk : U.ι.opensFunctor.map i ≫ j = k := Subsingleton.elim _ _
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hk]
  have he : restrictedBasisSection M U s = e.hom.app ⊤ (1 : Γ(U.toScheme,⊤)) := by
    exact (Equiv.apply_symm_apply R.unitHomEquivTop (restrictedBasisSection M U s)).symm.trans
      (congrArg R.unitHomEquivTop (ambientCompatibleFrameSection_hom M U e))
  have hn : q.app ⊤ (R.presheaf.map i.op a) =
      ((pullback U.ι).obj M).presheaf.map i.op (q.app U' a) :=
    ConcreteCategory.congr_hom (q.mapPresheaf.naturality i.op) a
  exact (congrArg (q.app ⊤).hom (hr.trans he).symm).trans
    (hn.trans (congrArg (((pullback U.ι).obj M).presheaf.map i.op).hom hs))

end EPI.ActualNativePulledFrameUnit
