import EPIActualPullbackOpenFrame
import BiranIISchemeModuleAffineCover
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Module

/-! Off support, the actual ideal module (not merely its extended ideal)
pulls back to the actual structure module. Factor through the genuine
open complement before taking an arbitrary pullback. -/
namespace BiranII.OffSupportIdealModule
open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

private def restrictedIdealInclusion
    {X Y : Scheme.{u}} (J : Y.IdealSheafData) (j : X ⟶ Y) [IsOpenImmersion j] :
    J.sheaf.restrict j ⟶ SheafOfModules.unit X.ringCatSheaf :=
  (restrictFunctor j).map J.sheafι ≫ (restrictUnitIso j).hom

private theorem restrictedIdealInclusion_isIso
    {X Y : Scheme.{u}} (J : Y.IdealSheafData) (j : X ⟶ Y) [IsOpenImmersion j]
    (hJ : J.comap j = ⊤) : IsIso (restrictedIdealInclusion J j) := by
  let f := restrictedIdealInclusion J j
  let U : Unit → X.Opens := fun _ => ⊤
  have hU : (⨆ i, U i) = ⊤ := by simp [U]
  apply BiranII.SchemeModuleAffineCover.isIso_of_affine_refinements f U hU
  intro _ V _
  let T : Y.affineOpens := ⟨j ''ᵁ V.val,V.property.image_of_isOpenImmersion j⟩
  let E := j.appIso V.val
  let e := J.sheaf.restrictAppIso j V.val
  have hφ (a : Γ(J.sheaf.restrict j,V.val)) :
      f.app V.val a = E.hom (J.sheafι.app T.val (e.hom a)) := rfl
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro a b hab
    exact (ConcreteCategory.bijective_of_isIso e.hom).1
      (J.sheafι_app_injective T.val ((ConcreteCategory.bijective_of_isIso E.hom).1
        ((hφ a).symm.trans (hab.trans (hφ b)))))
  · intro a
    let a₀ : Γ(X,V.val) := a
    let w : Γ(Y,T.val) := E.inv a₀
    have hw : w ∈ J.sections T.val := by
      have ha : a₀ ∈ (J.comap j).ideal V := by
        rw [hJ]
        exact Submodule.mem_top
      rw [J.ideal_comap_of_isOpenImmersion j V] at ha
      rw [J.sections_eq_ideal T]
      exact ha
    let z := J.sectionMk w hw
    let b := e.inv z
    refine ⟨b,(hφ b).trans ?_⟩
    have hb : e.hom b = z := e.inv_hom_id_apply z
    rw [hb, J.sheafι_app_sectionMk]
    exact E.inv_hom_id_apply a₀

def actual_off_support_ideal_module_pullback_unit
    {X Y : Scheme.{u}} (J : Y.IdealSheafData) (f : X ⟶ Y)
    (hJ : J.comap f = ⊤) :
    (pullback f).obj J.sheaf ≅ SheafOfModules.unit X.ringCatSheaf := by
  let W : Y.Opens := J.support.compl
  have hf : f ⁻¹ᵁ W = ⊤ := (Scheme.IdealSheafData.comap_eq_top_iff J f).mp hJ
  have hRange : Set.range f ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    exact hf.ge (Opens.mem_top x)
  let q : X ⟶ W.toScheme := IsOpenImmersion.lift W.ι f hRange
  have hq : q ≫ W.ι = f := IsOpenImmersion.lift_fac _ _ _
  have hW : J.comap W.ι = ⊤ := by
    apply (Scheme.IdealSheafData.comap_eq_top_iff J W.ι).mpr
    change W.ι ⁻¹ᵁ W = ⊤
    apply le_antisymm le_top
    intro x _
    exact x.property
  let e₀ := (restrictFunctorIsoPullback W.ι).app J.sheaf
  let _ : IsIso (restrictedIdealInclusion J W.ι) := restrictedIdealInclusion_isIso J W.ι hW
  let e := e₀.symm ≪≫ asIso (restrictedIdealInclusion J W.ι)
  exact (pullbackCongr hq.symm).app J.sheaf ≪≫ ((pullbackComp q W.ι).app J.sheaf).symm ≪≫
    (pullback q).mapIso e ≪≫ EPI.ActualPullbackOpenFrame.pullbackUnitIso q

end
end BiranII.OffSupportIdealModule
