import TauCeti.AlgebraicGeometry.Blowup.Modification
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order

/-! Conversely, every supplied codimension-one point of a native
blowup whose projection is outside the actual center has
a codimension-one image with the same order of every rational
function. The comparison is the actual complement isomorphism
on that very point. It does not choose a new strict transform. -/
namespace EPI.NativeBlowupOffCentreValuationExhaustion
open AlgebraicGeometry CategoryTheory TopologicalSpace Order Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_blowup_off_centre_valuation_exhaustion
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (I : Y.IdealSheafData) (z : CodimensionOnePoint I.blowup)
    (hz : I.blowupToBase (z : I.blowup) ∉ I.support) :
    let B := I.blowup
    let β := I.blowupToBase
    let _ : IsProper β := I.isProper_blowupToBase_of_isLocallyNoetherian
    let _ : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian β
    ∃ hInt : IsIntegral B,
      let _ : IsIntegral B := hInt
      ∃ hDom : IsDominant β,
        let _ : IsDominant β := hDom
        ∃ y : CodimensionOnePoint Y, (y : Y) = β (z : B) ∧
          ∀ f : Y.functionField, B.ord (β.functionFieldMap f) z = Y.ord f y := by
  let B := I.blowup
  let β := I.blowupToBase
  have hSupp : I.support ≠ ⊤ := by
    intro h
    apply hz
    exact (congrArg (fun S : TopologicalSpace.Closeds Y => β (z : B) ∈ S) h).mpr
      (show β (z : B) ∈ (⊤ : TopologicalSpace.Closeds Y) from Set.mem_univ _)
  let hInt : IsIntegral B := Scheme.IdealSheafData.isIntegral_blowup (I := I) hSupp
  let _ : IsIntegral B := hInt
  let _ : IsProper β := I.isProper_blowupToBase_of_isLocallyNoetherian
  let _ : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian β
  let _ : IsModification β := I.isModification_blowupToBase_of_irreducibleSpace hSupp
  let hDom : IsDominant β := inferInstance
  let _ : IsDominant β := hDom
  let U : Y.Opens := I.support.compl
  let V : B.Opens := β ⁻¹ᵁ U
  let ιV : V.toScheme ⟶ B := V.ι
  let j : V.toScheme ⟶ Y := ιV ≫ β
  let r : V.toScheme ⟶ U.toScheme := β ∣_ U
  let _ : IsIso r := I.isIso_blowupToBase_restrict_compl_support
  have hj : r ≫ U.ι = j := morphismRestrict_ι β U
  let _ : IsOpenImmersion j := by rw [← hj]; infer_instance
  let w : V.toScheme := ⟨(z : B),hz⟩
  have hProj : j w = β (z : B) := rfl
  have hCodim : coheight (β (z : B)) = 1 := by
    calc
      _ = coheight (j w) := congrArg coheight hProj.symm
      _ = coheight w := coheight_eq_of_isOpenImmersion j
      _ = coheight (ιV w) := (coheight_eq_of_isOpenImmersion ιV).symm
      _ = 1 := z.property
  let y : CodimensionOnePoint Y := ⟨β (z : B),hCodim⟩
  let _ : Nonempty V.toScheme := ⟨w⟩
  let _ : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion ιV
  let _ : IsLocallyNoetherian V.toScheme := isLocallyNoetherian_of_isOpenImmersion ιV
  let _ : IsDominant ιV := inferInstance
  let _ : IsDominant j := inferInstance
  refine ⟨hInt,hDom,y,rfl,?_⟩
  intro f
  calc
    _ = V.toScheme.ord (ιV.functionFieldMap (β.functionFieldMap f)) w :=
      (TauCeti.AlgebraicGeometry.Scheme.ord_functionFieldMap ιV (β.functionFieldMap f) w).symm
    _ = V.toScheme.ord (j.functionFieldMap f) w := by
      rw [show j.functionFieldMap = β.functionFieldMap ≫ ιV.functionFieldMap from
        Scheme.Hom.functionFieldMap_comp ιV β,ConcreteCategory.comp_apply]
    _ = Y.ord f (j w) := TauCeti.AlgebraicGeometry.Scheme.ord_functionFieldMap j f w
    _ = Y.ord f y := congrArg (Y.ord f) hProj

end
end EPI.NativeBlowupOffCentreValuationExhaustion
