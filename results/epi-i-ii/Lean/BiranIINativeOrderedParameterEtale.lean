import BiranIINativeOrderedParameterSplit
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.CategoryTheory.MorphismProperty.Limits

/-! A finite map of actual ordered affine parameter schemes, with the
given individual étale chart maps as its literal component arrows, is
étale. This is the actual finite product property obtained by base
change and composition using the exact native first/tail split. -/
namespace BiranII.NativeOrderedParameterEtale
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.NativeFiniteOrderedParameterRing BiranII.NativeFiniteOrderedParameterGeometry
open BiranII.NativeOrderedParameterSplit
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [CommRing k]

theorem actual_native_ordered_parameter_map_etale {n : ℕ}
    (A B : Fin n → CommAlgCat.{u} k)
    (f : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Spec (CommRingCat.of (B i)))
    (hf : ∀ i, f i ≫ Spec.map (CommRingCat.ofHom (algebraMap k (B i))) =
      Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (hEtale : ∀ i, Etale (f i))
    (F : orderedParameterScheme A ⟶ orderedParameterScheme B)
    (hG : F ≫ orderedParameterGround B = orderedParameterGround A)
    (hP : ∀ i, F ≫ orderedParameterProjection B i = orderedParameterProjection A i ≫ f i) :
    Etale F := by
  induction n with
  | zero =>
    let _ : IsIso (orderedParameterGround A) := actual_native_ordered_parameter_empty_ground_iso A
    let _ : IsIso (orderedParameterGround B) := actual_native_ordered_parameter_empty_ground_iso B
    have hF : F = orderedParameterGround A ≫ inv (orderedParameterGround B) := by
      apply (cancel_mono (orderedParameterGround B)).1
      rw [hG,Category.assoc,IsIso.inv_hom_id,Category.comp_id]
    rw [hF]
    infer_instance
  | succ n ih =>
    let A' : Fin n → CommAlgCat.{u} k := fun i => A i.succ
    let B' : Fin n → CommAlgCat.{u} k := fun i => B i.succ
    let gA₀ := Spec.map (CommRingCat.ofHom (algebraMap k (A 0)))
    let gB₀ := Spec.map (CommRingCat.ofHom (algebraMap k (B 0)))
    let gA' := orderedParameterGround A'
    let gB' := orderedParameterGround B'
    obtain ⟨g,hg,_⟩ := actual_ordered_parameter_scheme_product B' gA'
      (fun i => orderedParameterProjection A' i ≫ f i.succ) (by
        intro i
        rw [Category.assoc,hf]
        exact orderedParameterProjection_ground A' i)
    have hEg : Etale g := ih A' B' (fun i => f i.succ) (fun i => hf i.succ)
      (fun i => hEtale i.succ) g hg.1 hg.2
    obtain ⟨eA,hA₀,hAt,hAG⟩ := actual_native_ordered_parameter_split_first A
    obtain ⟨eB,hB₀,hBt,hBG⟩ := actual_native_ordered_parameter_split_first B
    let pA := pullback gA₀ gA'
    let pB := pullback gB₀ gB'
    let Pmap : pA ⟶ pB := pullback.map gA₀ gA' gB₀ gB' (f 0) g (𝟙 _)
      ((Category.comp_id _).trans (hf 0).symm)
      ((Category.comp_id _).trans hg.1.symm)
    let hMult : MorphismProperty.IsMultiplicative (@Etale : MorphismProperty Scheme.{u}) :=
      inferInstance
    let _ : MorphismProperty.IsStableUnderComposition (@Etale : MorphismProperty Scheme.{u}) :=
      hMult.toIsStableUnderComposition
    have hEP : Etale Pmap :=
      MorphismProperty.pullbackMap (P := (@Etale : MorphismProperty Scheme.{u}))
        (f := gA₀) (g := gA') (f' := gB₀) (g' := gB') (i₁ := f 0) (i₂ := g)
        (hEtale 0) hEg (hf 0).symm hg.1.symm
    have hMap₀ : Pmap ≫ pullback.fst gB₀ gB' = pullback.fst gA₀ gA' ≫ f 0 :=
      pullback.lift_fst _ _ _
    have hMap' : Pmap ≫ pullback.snd gB₀ gB' = pullback.snd gA₀ gA' ≫ g :=
      pullback.lift_snd _ _ _
    have hEq : F ≫ eB.hom = eA.hom ≫ Pmap := by
      apply pullback.hom_ext
      · change (F ≫ eB.hom) ≫ pullback.fst gB₀ gB' =
          (eA.hom ≫ Pmap) ≫ pullback.fst gB₀ gB'
        calc
          _ = F ≫ orderedParameterProjection B 0 := by rw [Category.assoc,hB₀]
          _ = orderedParameterProjection A 0 ≫ f 0 := hP 0
          _ = (eA.hom ≫ pullback.fst gA₀ gA') ≫ f 0 :=
            congrArg (fun z => z ≫ f 0) hA₀.symm
          _ = eA.hom ≫ (Pmap ≫ pullback.fst gB₀ gB') := by rw [Category.assoc,hMap₀]
          _ = _ := (Category.assoc _ _ _).symm
      · change (F ≫ eB.hom) ≫ pullback.snd gB₀ gB' =
          (eA.hom ≫ Pmap) ≫ pullback.snd gB₀ gB'
        apply actual_native_ordered_parameter_hom_ext B'
        · calc
            _ = F ≫ ((eB.hom ≫ pullback.snd gB₀ gB') ≫ gB') := by
              simp only [Category.assoc,gB']
            _ = F ≫ orderedParameterGround B := congrArg (fun z => F ≫ z) hBG
            _ = orderedParameterGround A := hG
            _ = (eA.hom ≫ pullback.snd gA₀ gA') ≫ gA' := hAG.symm
            _ = (eA.hom ≫ pullback.snd gA₀ gA') ≫ (g ≫ gB') :=
              congrArg (fun z => (eA.hom ≫ pullback.snd gA₀ gA') ≫ z) hg.1.symm
            _ = eA.hom ≫ (Pmap ≫ pullback.snd gB₀ gB') ≫ gB' := by
              rw [hMap']
              simp only [Category.assoc]
            _ = _ := by simp only [Category.assoc,gB']
        · intro i
          calc
            _ = F ≫ ((eB.hom ≫ pullback.snd gB₀ gB') ≫ orderedParameterProjection B' i) := by
              simp only [Category.assoc]
            _ = F ≫ orderedParameterProjection B i.succ := congrArg (fun z => F ≫ z) (hBt i)
            _ = orderedParameterProjection A i.succ ≫ f i.succ := hP i.succ
            _ = ((eA.hom ≫ pullback.snd gA₀ gA') ≫ orderedParameterProjection A' i) ≫ f i.succ :=
              congrArg (fun z => z ≫ f i.succ) (hAt i).symm
            _ = (eA.hom ≫ pullback.snd gA₀ gA') ≫ (g ≫ orderedParameterProjection B' i) := by
              rw [hg.2]
              simp only [Category.assoc]
            _ = eA.hom ≫ (Pmap ≫ pullback.snd gB₀ gB') ≫ orderedParameterProjection B' i := by
              rw [hMap']
              simp only [Category.assoc]
            _ = _ := by simp only [Category.assoc]
    have hF : F = (eA.hom ≫ Pmap) ≫ eB.inv := by
      calc
        _ = (F ≫ eB.hom) ≫ eB.inv := by simp
        _ = _ := congrArg (fun z => z ≫ eB.inv) hEq
    let _ : Etale Pmap := hEP
    rw [hF]
    infer_instance

end
end BiranII.NativeOrderedParameterEtale
