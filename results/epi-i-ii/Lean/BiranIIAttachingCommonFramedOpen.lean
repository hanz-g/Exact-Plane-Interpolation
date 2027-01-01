import BiranIIOffSupportIdealModule

/-! The one actual open needed for the restriction of the whole line:
the horizontal ideal is the unit and D0 is pulled back from a frame at the
same marked ground point. No theorem about ordinary closed-ideal pullback. -/
namespace BiranII.AttachingCommonFramedOpen
open AlgebraicGeometry CategoryTheory TopologicalSpace
open BiranII.OffSupportIdealModule
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem attaching_arrow_factors_common_framed_open
    {T X Y K : Scheme.{u}} (j : T ⟶ X) (f : X ⟶ Y)
    (p : K ⟶ Y) (κ : T ⟶ K) (hRead : j ≫ f = κ ≫ p)
    (J : X.IdealSheafData) (hJ : J.comap j = ⊤)
    (D₀ : Y.Modules) (U : Y.Opens) (pU : K ⟶ U.toScheme) (hpU : pU ≫ U.ι = p)
    (eU : (pullback U.ι).obj D₀ ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    let V : X.Opens := J.support.compl ⊓ f ⁻¹ᵁ U
    ∃ (jV : T ⟶ V.toScheme) (fV : V.toScheme ⟶ U.toScheme),
      jV ≫ V.ι = j ∧ fV ≫ U.ι = V.ι ≫ f ∧ J.comap V.ι = ⊤ ∧
        Nonempty ((restrictFunctor V.ι).obj ((pullback f).obj D₀) ≅
          SheafOfModules.unit V.toScheme.ringCatSheaf) ∧
        Nonempty ((restrictFunctor V.ι).obj J.sheaf ≅
          SheafOfModules.unit V.toScheme.ringCatSheaf) := by
  intro V
  have hOff : j ⁻¹ᵁ J.support.compl = ⊤ :=
    (Scheme.IdealSheafData.comap_eq_top_iff J j).mp hJ
  have hV : Set.range j ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    have hD : f (j z) ∈ U := by
      rw [← Scheme.Hom.comp_apply, hRead, Scheme.Hom.comp_apply, ← hpU, Scheme.Hom.comp_apply]
      exact (pU (κ z)).property
    exact ⟨hOff.ge (Opens.mem_top z),hD⟩
  let jV := IsOpenImmersion.lift V.ι j hV
  have hjV : jV ≫ V.ι = j := IsOpenImmersion.lift_fac _ _ _
  have hFU : Set.range (V.ι ≫ f) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    exact z.property.2
  let fV := IsOpenImmersion.lift U.ι (V.ι ≫ f) hFU
  have hfV : fV ≫ U.ι = V.ι ≫ f := IsOpenImmersion.lift_fac _ _ _
  have hW : J.comap V.ι = ⊤ := by
    apply (Scheme.IdealSheafData.comap_eq_top_iff J V.ι).mpr
    apply le_antisymm le_top
    intro x _
    exact x.property.1
  let O : V.toScheme.Modules := SheafOfModules.unit V.toScheme.ringCatSheaf
  let eD : (restrictFunctor V.ι).obj ((pullback f).obj D₀) ≅ O :=
    (restrictFunctorIsoPullback V.ι).app ((pullback f).obj D₀) ≪≫
      (pullbackComp V.ι f).app D₀ ≪≫ (pullbackCongr hfV.symm).app D₀ ≪≫
      ((pullbackComp fV U.ι).app D₀).symm ≪≫
      (pullback fV).mapIso eU ≪≫ EPI.ActualPullbackOpenFrame.pullbackUnitIso fV
  let eH : (restrictFunctor V.ι).obj J.sheaf ≅ O :=
    (restrictFunctorIsoPullback V.ι).app J.sheaf ≪≫
      actual_off_support_ideal_module_pullback_unit J V.ι hW
  exact ⟨jV,fV,hjV,hfV,hW,⟨eD⟩,⟨eH⟩⟩

end
end BiranII.AttachingCommonFramedOpen
