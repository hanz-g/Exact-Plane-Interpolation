import BiranIIJointOrdinaryReducedMarks
import BiranIIFiniteSchematicUnionClosedAmbient
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Blowup.Pullback

/-! Actual coefficient-field base change of a finite distinct rational
marked blowup on ANY Cartesian square. The actual lifted labelled
sections determine exactly the inverse-image center. The native
blowup comparison is Cartesian, and each separate marked total
exceptional ideal pulls back to the same label. This can be iterated
without choosing different markings or an arbitrary chart. -/
namespace EPI.NativeMarkedBlowupFieldBaseChange
open AlgebraicGeometry CategoryTheory Limits Scheme.IdealSheafData
open BiranII.JointOrdinary BiranII.FiniteSchematicUnionClosedAmbient
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v
variable {k L : Type u} [Field k] [Field L] [Algebra k L] {Y Y' : Scheme.{u}}
variable {ι : Type v} [Fintype ι]

theorem actual_native_marked_blowup_field_basechange
    (π : Y ⟶ Spec (CommRingCat.of k)) [IsSeparated π]
    (π' : Y' ⟶ Spec (CommRingCat.of L)) (e : Y' ⟶ Y)
    (H : IsPullback e π' π (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (m : ι → (Spec (CommRingCat.of k) ⟶ Y))
    (hm : ∀ i, m i ≫ π = 𝟙 _) (hDistinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k))) :
    let a := Spec.map (CommRingCat.ofHom (algebraMap k L))
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    ∃ q : ι → (Spec (CommRingCat.of L) ⟶ Y'),
      (∀ i, IsPullback (q i) a e (m i) ∧ q i ≫ π' = 𝟙 _ ∧
        (q i).ker = (m i).ker.comap e) ∧
      Function.Injective (fun i => q i (⊥ : PrimeSpectrum L)) ∧
      let J : Y'.IdealSheafData := ⨅ i, (q i).ker
      ∃ hJ : J = I.comap e,
        let b := I.blowupMapOfEq hJ
        IsPullback J.blowupToBase b e I.blowupToBase ∧
        IsPullback b (J.blowupToBase ≫ π') (I.blowupToBase ≫ π) a ∧
        (∀ i, ((m i).ker.comap I.blowupToBase).comap b =
          (q i).ker.comap J.blowupToBase) := by
  classical
  let a := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let I : Y.IdealSheafData := ⨅ i, (m i).ker
  let _ : ∀ i, IsClosedImmersion (m i) :=
    fun i => (m i).isClosedImmersion_of_comp_eq_id (hm i)
  let _ : IsSeparated π' := MorphismProperty.of_isPullback (P := @IsSeparated) H inferInstance
  let hw (i : ι) : (𝟙 (Spec (CommRingCat.of L))) ≫ a = (a ≫ m i) ≫ π := by
    rw [Category.id_comp,Category.assoc,hm i,Category.comp_id]
  let q (i : ι) : Spec (CommRingCat.of L) ⟶ Y' := H.flip.lift _ _ (hw i)
  have hGround (i : ι) : q i ≫ π' = 𝟙 _ := H.flip.lift_fst _ _ _
  have hProj (i : ι) : q i ≫ e = a ≫ m i := H.flip.lift_snd _ _ _
  have hKer (i : ι) : (q i).ker = (m i).ker.comap e :=
    H.ker_eq_comap_of_comp_eq_id (hm i) (hGround i) (hProj i)
  have hCart (i : ι) : IsPullback (q i) a e (m i) := by
    have hR : IsPullback (q i ≫ π') a a (m i ≫ π) := by
      rw [hGround i,hm i]
      exact IsPullback.id_horiz a
    exact IsPullback.of_right hR (hProj i) H.flip
  have hPoint (i : ι) : e (q i (⊥ : PrimeSpectrum L)) = m i (⊥ : PrimeSpectrum k) := by
    have h := congrArg (fun f : Spec (CommRingCat.of L) ⟶ Y =>
      f (⊥ : PrimeSpectrum L)) (hProj i)
    change e (q i (⊥ : PrimeSpectrum L)) = m i (a (⊥ : PrimeSpectrum L)) at h
    exact h.trans (congrArg (m i) (Subsingleton.elim _ _))
  have hDistinct' : Function.Injective (fun i => q i (⊥ : PrimeSpectrum L)) := by
    intro i j h
    exact hDistinct ((hPoint i).symm.trans ((congrArg e h).trans (hPoint j)))
  let J : Y'.IdealSheafData := ⨅ i, (q i).ker
  have hI : I = ∏ i, (m i).ker := marked_product π m hm hDistinct
  have hJprod : J = ∏ i, (q i).ker := marked_product π' q hGround hDistinct'
  have hJ : J = I.comap e := by
    rw [hJprod,hI,comap_prod]
    exact Finset.prod_congr rfl (fun i _ => hKer i)
  have hFlatA : Flat a := coefficient_field_specMap_flat (CommRingCat.of L)
    (CommRingCat.ofHom (algebraMap k L))
  let _ : Flat e := MorphismProperty.of_isPullback (P := @Flat) H.flip hFlatA
  let b := I.blowupMapOfEq hJ
  have hB : IsPullback J.blowupToBase b e I.blowupToBase :=
    I.isPullback_blowupMapOfEq_of_flat hJ
  refine ⟨q,fun i => ⟨hCart i,hGround i,hKer i⟩,hDistinct',hJ,hB,
    hB.flip.paste_vert H,?_⟩
  intro i
  change ((m i).ker.comap I.blowupToBase).comap (I.blowupMapOfEq hJ) =
    (q i).ker.comap J.blowupToBase
  rw [← comap_comp,I.blowupMapOfEq_blowupToBase hJ,comap_comp,← hKer i]

end
end EPI.NativeMarkedBlowupFieldBaseChange
