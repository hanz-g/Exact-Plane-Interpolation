import BiranIINativeOriginalTraitGenericComparison
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-! Actual original Prop2.1: the actual descended integral curve on
(X_F)_E becomes a literal closed integral subscheme of the original
family's native generic-stalk fibre after extension trait base change.
The ideal, all actual projection arrows and curve-level inclusion
are read back through the same native Cartesian isomorphism. -/
namespace BiranII.NativeOriginalTraitGenericCurve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_original_trait_generic_curve
    (R F D E : Type u) [CommRing R] [Field F] [Algebra R F]
    [CommRing D] [IsDomain D] [Field E] [Algebra F E] [Algebra D E] [IsFractionRing D E]
    (b : R →+* D)
    (hComp : (algebraMap D E).comp b = (algebraMap F E).comp (algebraMap R F))
    {X : Scheme.{u}} (r : X ⟶ Spec (CommRingCat.of R))
    (J : (pullback (pullback.snd r
      (Spec.map (CommRingCat.ofHom (algebraMap R F))))
        (Spec.map (CommRingCat.ofHom (algebraMap F E)))).IdealSheafData)
    [IsIntegral J.subscheme] :
    let aF := Spec.map (CommRingCat.ofHom (algebraMap R F))
    let aFE := Spec.map (CommRingCat.ofHom (algebraMap F E))
    let aD := Spec.map (CommRingCat.ofHom b)
    let _X_F := pullback r aF
    let _X_D := pullback r aD
    let X_E := pullback (pullback.snd r aF) aFE
    let τD := (Spec (CommRingCat.of D)).fromSpecStalk
      (genericPoint (Spec (CommRingCat.of D)))
    let e := specFractionRingIsoFunctionField D E
    let pD := pullback.snd r aD
    let X_η := pullback pD τD
    ∃ (q : X_E ≅ X_η) (I : X_η.IdealSheafData) (v : J.subscheme ≅ I.subscheme),
      I.comap q.hom = J ∧
      q.hom ≫ pullback.fst pD τD ≫ pullback.fst r aD =
        pullback.fst (pullback.snd r aF) aFE ≫ pullback.fst r aF ∧
      q.hom ≫ pullback.snd pD τD = pullback.snd (pullback.snd r aF) aFE ≫ e.hom ∧
      v.hom ≫ I.subschemeι = J.subschemeι ≫ q.hom ∧
      IsIntegral I.subscheme ∧ topologicalKrullDim I.subscheme = topologicalKrullDim J.subscheme := by
  intro aF aFE aD _X_F X_D X_E τD e pD X_η
  obtain ⟨w,hw,H⟩ :=
    BiranII.NativeOriginalTraitGenericComparison.actual_native_original_trait_generic_comparison
      R F D E b hComp r
  let q : X_E ≅ X_η := H.isoPullback
  let I := J.comap q.inv
  let u : I.subscheme ⟶ J.subscheme :=
    subschemeMap I J q.inv (J.le_map_comap q.inv)
  let _ : IsIso u := (J.isPullback_comap_subschemeι q.inv).isIso_snd_of_isIso
  let v : J.subscheme ≅ I.subscheme := (asIso u).symm
  have hI : I.comap q.hom = J := by
    change (J.comap q.inv).comap q.hom = J
    rw [← comap_comp,q.hom_inv_id,comap_id]
  have hX : q.hom ≫ pullback.fst pD τD ≫ pullback.fst r aD =
      pullback.fst (pullback.snd r aF) aFE ≫ pullback.fst r aF := by
    calc
      _ = w ≫ pullback.fst r aD := (Category.assoc _ _ _).symm.trans
        (congrArg (fun z : X_E ⟶ X_D => z ≫ pullback.fst r aD) H.isoPullback_hom_fst)
      _ = _ := hw
  have hp : q.hom ≫ pullback.snd pD τD =
      pullback.snd (pullback.snd r aF) aFE ≫ e.hom := H.isoPullback_hom_snd
  have hu : u ≫ J.subschemeι = I.subschemeι ≫ q.inv :=
    subschemeMap_subschemeι I J q.inv (J.le_map_comap q.inv)
  have hv : v.hom ≫ I.subschemeι = J.subschemeι ≫ q.hom := by
    apply (cancel_mono q.inv).mp
    calc
      _ = v.hom ≫ I.subschemeι ≫ q.inv := Category.assoc _ _ _
      _ = v.hom ≫ u ≫ J.subschemeι := congrArg (fun a => v.hom ≫ a) hu.symm
      _ = J.subschemeι := by
        rw [← Category.assoc,show v.hom ≫ u = 𝟙 J.subscheme from v.hom_inv_id,Category.id_comp]
      _ = J.subschemeι ≫ 𝟙 X_E :=
        (Category.comp_id (show J.subscheme ⟶ X_E from J.subschemeι)).symm
      _ = J.subschemeι ≫ (q.hom ≫ q.inv) :=
        congrArg (fun a : X_E ⟶ X_E => J.subschemeι ≫ a) q.hom_inv_id.symm
      _ = _ := (Category.assoc _ _ _).symm
  have hInt : IsIntegral I.subscheme := IsIntegral.of_isIso v.hom
  have hDim : topologicalKrullDim I.subscheme = topologicalKrullDim J.subscheme :=
    (v.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq).symm
  exact ⟨q,I,v,hI,hX,hp,hv,hInt,hDim⟩

end
end BiranII.NativeOriginalTraitGenericCurve
