import BiranIISchemeModuleAffineCover
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! The module pullback and inverse image ideal agree along the actual open
chart, preserving the structure-module inclusion. Uses the pinned public
restriction functor and hence avoids the broad flat pullback module. -/
namespace BiranII.IdealModuleOpenRestriction
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

variable {X Y : Scheme.{u}} (J : Y.IdealSheafData)
variable (j : X ⟶ Y) [IsOpenImmersion j]

private def actualRestrictedIdealToStructure :
    J.sheaf.restrict j ⟶ SheafOfModules.unit X.ringCatSheaf :=
  (restrictFunctor j).map J.sheafι ≫ (restrictUnitIso j).hom

private theorem actual_restricted_ideal_lands (U : X.Opens) (a : Γ(J.sheaf.restrict j,U)) :
    (actualRestrictedIdealToStructure J j).app U a ∈ (J.comap j).sections U := by
  let f := actualRestrictedIdealToStructure J j
  apply Scheme.IdealSheafData.mem_sections_of_forall_affineOpens
  intro V ι
  have hn : X.presheaf.map ι.op (f.app U a) =
      f.app V.val ((J.sheaf.restrict j).presheaf.map ι.op a) :=
    (ConcreteCategory.congr_hom (f.mapPresheaf.naturality ι.op) a).symm
  rw [hn]
  let T : Y.affineOpens := ⟨j ''ᵁ V.val,V.property.image_of_isOpenImmersion j⟩
  let E : Γ(Y,T.val) ≅ Γ(X,V.val) := j.appIso V.val
  let e := J.sheaf.restrictAppIso j V.val
  let w := e.hom ((J.sheaf.restrict j).presheaf.map ι.op a)
  let c : Γ(Y,T.val) := J.sheafι.app T.val w
  change E.hom c ∈ (J.comap j).ideal V
  rw [J.ideal_comap_of_isOpenImmersion j V]
  change E.inv (E.hom c) ∈ J.ideal T
  have hc : c ∈ J.ideal T := J.sections_eq_ideal T ▸ J.sheafι_app_mem T.val w
  exact Eq.mp (congrArg (fun z : Γ(Y,T.val) => z ∈ J.ideal T) (E.hom_inv_id_apply c).symm) hc

private def actualRestrictedIdealMap : J.sheaf.restrict j ⟶ (J.comap j).sheaf :=
  (J.comap j).sheafLift (actualRestrictedIdealToStructure J j) (actual_restricted_ideal_lands J j)

private theorem actualRestrictedIdealMap_readback :
    actualRestrictedIdealMap J j ≫ (J.comap j).sheafι = actualRestrictedIdealToStructure J j :=
  (J.comap j).sheafLift_ι _ _

private theorem actualRestrictedIdealMap_isIso : IsIso (actualRestrictedIdealMap J j) := by
  let f := actualRestrictedIdealMap J j
  let U : Unit → X.Opens := fun _ => ⊤
  have hU : (⨆ i, U i) = ⊤ := by simp [U]
  apply BiranII.SchemeModuleAffineCover.isIso_of_affine_refinements f U hU
  intro _ V _
  let K := J.comap j
  let T : Y.affineOpens := ⟨j ''ᵁ V.val,V.property.image_of_isOpenImmersion j⟩
  let E := j.appIso V.val
  let e := J.sheaf.restrictAppIso j V.val
  have hφ (a : Γ(J.sheaf.restrict j,V.val)) :
      K.sheafι.app V.val (f.app V.val a) = E.hom (J.sheafι.app T.val (e.hom a)) := by
    exact ConcreteCategory.congr_hom
      (congrArg (fun (g : J.sheaf.restrict j ⟶ SheafOfModules.unit X.ringCatSheaf) => g.app V.val)
        (actualRestrictedIdealMap_readback J j)) a
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro a b hab
    exact (ConcreteCategory.bijective_of_isIso e.hom).1
      (J.sheafι_app_injective T.val ((ConcreteCategory.bijective_of_isIso E.hom).1
        ((hφ a).symm.trans ((congrArg (K.sheafι.app V.val) hab).trans (hφ b)))))
  · intro a
    let a₀ : Γ(X,V.val) := K.sheafι.app V.val a
    let w : Γ(Y,T.val) := E.inv a₀
    have hw : w ∈ J.sections T.val := by
      have ha : a₀ ∈ K.ideal V := K.sections_eq_ideal V ▸ K.sheafι_app_mem V.val a
      change a₀ ∈ (J.comap j).ideal V at ha
      rw [J.ideal_comap_of_isOpenImmersion j V] at ha
      rw [J.sections_eq_ideal T]
      exact ha
    let b := e.inv (J.sectionMk w hw)
    refine ⟨b,K.sheafι_app_injective V.val ((hφ b).trans ?_)⟩
    have hB : e.hom b = J.sectionMk w hw := e.inv_hom_id_apply _
    rw [hB, J.sheafι_app_sectionMk]
    exact E.inv_hom_id_apply a₀

def actualIdealRestrictIso :
    J.sheaf.restrict j ≅ (J.comap j).sheaf := by
  let _ : IsIso (actualRestrictedIdealMap J j) := actualRestrictedIdealMap_isIso J j
  exact asIso (actualRestrictedIdealMap J j)

theorem actual_ideal_restrict_iso_over_structure :
    (actualIdealRestrictIso J j).hom ≫ (J.comap j).sheafι =
      (restrictFunctor j).map J.sheafι ≫ (restrictUnitIso j).hom :=
  actualRestrictedIdealMap_readback J j

def actualIdealOpenPullbackIso :
    (pullback j).obj J.sheaf ≅ (J.comap j).sheaf :=
  ((restrictFunctorIsoPullback j).app J.sheaf).symm ≪≫ actualIdealRestrictIso J j

end
end BiranII.IdealModuleOpenRestriction
