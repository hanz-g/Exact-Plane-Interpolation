import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Original Prop2.1 exact trait base change: the actual intermediate
fraction-field fibre from X_F, where the genuine ideal descended,
is the literal generic-stalk fibre of the original family pulled to
the actual extension trait D. Both maps to the original X and to the
actual chosen fraction field are preserved. This uses the genuine
native chosen fraction-field isomorphism and Cartesian pasting, not
a new ambient curve or an assumed isomorphism. -/
namespace BiranII.NativeOriginalTraitGenericComparison
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti TopologicalSpace
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_original_trait_generic_comparison
    (R F D E : Type u) [CommRing R] [Field F] [Algebra R F]
    [CommRing D] [IsDomain D] [Field E] [Algebra F E] [Algebra D E] [IsFractionRing D E]
    (b : R →+* D)
    (hComp : (algebraMap D E).comp b = (algebraMap F E).comp (algebraMap R F))
    {X : Scheme.{u}} (r : X ⟶ Spec (CommRingCat.of R)) :
    let aF := Spec.map (CommRingCat.ofHom (algebraMap R F))
    let aFE := Spec.map (CommRingCat.ofHom (algebraMap F E))
    let aD := Spec.map (CommRingCat.ofHom b)
    let _X_F := pullback r aF
    let X_D := pullback r aD
    let X_E := pullback (pullback.snd r aF) aFE
    let τD := (Spec (CommRingCat.of D)).fromSpecStalk
      (genericPoint (Spec (CommRingCat.of D)))
    let e := specFractionRingIsoFunctionField D E
    ∃ w : X_E ⟶ X_D,
      w ≫ pullback.fst r aD =
        pullback.fst (pullback.snd r aF) aFE ≫ pullback.fst r aF ∧
      IsPullback w (pullback.snd (pullback.snd r aF) aFE ≫ e.hom)
        (pullback.snd r aD) τD := by
  intro aF aFE aD _X_F X_D X_E τD e
  let aE := Spec.map (CommRingCat.ofHom (algebraMap D E))
  let u : CommRingCat.of R ⟶ CommRingCat.of F := CommRingCat.ofHom (algebraMap R F)
  let v : CommRingCat.of F ⟶ CommRingCat.of E := CommRingCat.ofHom (algebraMap F E)
  let b' : CommRingCat.of R ⟶ CommRingCat.of D := CommRingCat.ofHom b
  let c : CommRingCat.of D ⟶ CommRingCat.of E := CommRingCat.ofHom (algebraMap D E)
  have hRing : u ≫ v = b' ≫ c := by
    change CommRingCat.ofHom ((algebraMap F E).comp (algebraMap R F)) =
      CommRingCat.ofHom ((algebraMap D E).comp b)
    exact congrArg CommRingCat.ofHom hComp.symm
  have hBase : aFE ≫ aF = aE ≫ aD :=
    (Spec.map_comp u v).symm.trans ((congrArg Spec.map hRing).trans (Spec.map_comp b' c))
  let j : X_E ⟶ X := pullback.fst (pullback.snd r aF) aFE ≫ pullback.fst r aF
  let p : X_E ⟶ Spec (CommRingCat.of E) := pullback.snd (pullback.snd r aF) aFE
  have hOuter : IsPullback j p r (aE ≫ aD) := by
    rw [← hBase]
    exact (IsPullback.of_hasPullback (pullback.snd r aF) aFE).paste_horiz
      (IsPullback.of_hasPullback r aF)
  have hCond : j ≫ r = (p ≫ aE) ≫ aD :=
    hOuter.w.trans (Category.assoc _ _ _).symm
  let w : X_E ⟶ X_D := pullback.lift j (p ≫ aE) hCond
  have hw : w ≫ pullback.fst r aD = j := pullback.lift_fst _ _ _
  have hp : w ≫ pullback.snd r aD = p ≫ aE := pullback.lift_snd _ _ _
  have hOuter' : IsPullback (w ≫ pullback.fst r aD) p r (aE ≫ aD) := by
    rw [hw]
    exact hOuter
  have H : IsPullback w p (pullback.snd r aD) aE :=
    hOuter'.of_right hp (IsPullback.of_hasPullback r aD)
  have hE : e.hom ≫ τD = aE := specFractionRingIsoFunctionField_hom_fromSpecStalk D E
  have H' : IsPullback w (p ≫ e.hom) (pullback.snd r aD) τD :=
    H.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _)
      (by simp) (by simp) (by simp)
      (by simpa only [Iso.refl_hom,Category.comp_id] using hE.symm)
  exact ⟨w,hw,H'⟩

end
end BiranII.NativeOriginalTraitGenericComparison
