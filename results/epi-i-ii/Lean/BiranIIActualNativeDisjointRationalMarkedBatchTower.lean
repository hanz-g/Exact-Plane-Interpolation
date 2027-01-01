import EPINativeProductBlowupTower
import BiranIIJointOrdinaryReducedMarks
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-! Corollary 4.7: the actual outer surface is the one original plane
blowup at the disjoint union of retained ordinary marks and attaching
centres. Construct the centres on the first blowup through the actual
off-centre open isomorphism. The product-blowup isomorphism retains
every total exceptional ideal, not just the sum of exceptional classes. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v w

theorem actual_native_disjoint_rational_marked_batch_tower
    {k : Type u} [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X]
    (π : X ⟶ Spec (.of k)) [IsSeparated π]
    {A : Type v} {B : Type w} [Fintype A] [Fintype B]
    (m : A ⊕ B → (Spec (.of k) ⟶ X))
    (hm : ∀ i, m i ≫ π = 𝟙 (Spec (.of k)))
    (hSep : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k))) :
    let I : X.IdealSheafData := ⨅ i : A, (m (.inl i)).ker
    let P : X.IdealSheafData := ⨅ i : A ⊕ B, (m i).ker
    ∃ q : B → (Spec (.of k) ⟶ I.blowup),
      (∀ i, IsClosedImmersion (q i) ∧
        q i ≫ I.blowupToBase = m (.inr i) ∧
        IsPullback (q i) (𝟙 (Spec (.of k))) I.blowupToBase (m (.inr i)) ∧
        (q i).ker = (m (.inr i)).ker.comap I.blowupToBase ∧
        (∀ q' : Spec (.of k) ⟶ I.blowup,
          q' ≫ I.blowupToBase = m (.inr i) → q'=q i)) ∧
      let L : I.blowup.IdealSheafData := ⨅ i, (q i).ker
      ∃ e : L.blowup ≅ P.blowup,
        e.hom ≫ P.blowupToBase = L.blowupToBase ≫ I.blowupToBase ∧
        (∀ i : A, ((m (.inl i)).ker.comap P.blowupToBase).comap e.hom =
          ((m (.inl i)).ker.comap I.blowupToBase).comap L.blowupToBase) ∧
        ∀ i : B, ((m (.inr i)).ker.comap P.blowupToBase).comap e.hom =
          (q i).ker.comap L.blowupToBase := by
  classical
  intro I P
  let a := I.blowupToBase
  let J : X.IdealSheafData := ⨅ i : B, (m (.inr i)).ker
  have hLeft : Function.Injective (fun i : A => m (.inl i) (⊥ : PrimeSpectrum k)) :=
    fun _ _ h => Sum.inl.inj (hSep h)
  have hRight : Function.Injective (fun i : B => m (.inr i) (⊥ : PrimeSpectrum k)) :=
    fun _ _ h => Sum.inr.inj (hSep h)
  have hSupport : (I.support : Set X) = ⋃ i : A, Set.range (m (.inl i)) :=
    marked_support π (fun i : A => m (.inl i)) (fun i => hm (.inl i)) hLeft
  have hExists (i : B) : ∃ q : Spec (.of k) ⟶ I.blowup,
      IsClosedImmersion q ∧ q ≫ a = m (.inr i) ∧
      IsPullback q (𝟙 (Spec (.of k))) a (m (.inr i)) ∧
      q.ker = (m (.inr i)).ker.comap a ∧
      (∀ q' : Spec (.of k) ⟶ I.blowup, q' ≫ a = m (.inr i) → q'=q) := by
    let _ : IsClosedImmersion (m (.inr i)) := (m (.inr i)).isClosedImmersion_of_comp_eq_id (hm (.inr i))
    let U : X.Opens := I.support.compl
    let V : I.blowup.Opens := a ⁻¹ᵁ U
    have hRange : Set.range (m (.inr i)) ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z,rfl⟩ hi
      change m (.inr i) z ∈ (I.support : Set X) at hi
      rw [hSupport] at hi
      obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hi
      obtain ⟨z',hz'⟩ := hl
      have hh : m (.inl l) (⊥ : PrimeSpectrum k) = m (.inr i) (⊥ : PrimeSpectrum k) := by
        calc
          _ = m (.inl l) z' := congrArg (fun x => m (.inl l) x) (Subsingleton.elim _ _)
          _ = m (.inr i) z := hz'
          _ = _ := congrArg (fun x => m (.inr i) x) (Subsingleton.elim _ _)
      cases hSep hh
    let l : Spec (.of k) ⟶ U.toScheme := IsOpenImmersion.lift U.ι (m (.inr i)) hRange
    have hl : l ≫ U.ι = m (.inr i) := IsOpenImmersion.lift_fac _ _ _
    let r : V.toScheme ⟶ U.toScheme := a ∣_ U
    let _ : IsIso r := I.isIso_blowupToBase_restrict_compl_support
    let q : Spec (.of k) ⟶ I.blowup := (l ≫ inv r) ≫ V.ι
    have h0 : IsPullback (𝟙 (Spec (.of k))) (l ≫ inv r) l r :=
      IsPullback.of_horiz_isIso ⟨by
        rw [Category.id_comp,Category.assoc,IsIso.inv_hom_id,Category.comp_id]⟩
    have hU : IsPullback r V.ι U.ι a := isPullback_morphismRestrict a U
    have hPB : IsPullback q (𝟙 (Spec (.of k))) a (m (.inr i)) := by
      have h := (h0.paste_vert hU).flip
      rw [hl] at h
      exact h
    have hq : q ≫ a = m (.inr i) := hPB.w.trans (Category.id_comp _)
    let _ : IsClosedImmersion q :=
      MorphismProperty.of_isPullback (P := @IsClosedImmersion) hPB.flip inferInstance
    refine ⟨q,inferInstance,hq,hPB,ker_eq_comap_of_isPullback (m (.inr i)) hPB,?_⟩
    intro q' hq'
    calc
      q' = l ≫ inv r ≫ V.ι :=
        I.eq_comp_inv_blowupToBase_restrict_compl_support q' l (hq'.trans hl.symm)
      _ = q := (Category.assoc _ _ _).symm
  choose q hq using hExists
  let L : I.blowup.IdealSheafData := ⨅ i, (q i).ker
  have hqGround (i : B) : q i ≫ a ≫ π = 𝟙 (Spec (.of k)) := by
    rw [← Category.assoc,(hq i).2.1,hm]
  have hqInj : Function.Injective (fun i => q i (⊥ : PrimeSpectrum k)) := by
    intro i j h
    have hh := congrArg (fun x => a x) h
    let z : ↥(Spec (.of k)) := (⊥ : PrimeSpectrum k)
    have hi : a (q i z) = m (.inr i) z :=
      (Scheme.Hom.comp_apply (q i) a z).symm.trans
        (congrArg (fun f : Spec (.of k) ⟶ X => f z) (hq i).2.1)
    have hj : a (q j z) = m (.inr j) z :=
      (Scheme.Hom.comp_apply (q j) a z).symm.trans
        (congrArg (fun f : Spec (.of k) ⟶ X => f z) (hq j).2.1)
    exact hRight (hi.symm.trans (hh.trans hj))
  have hprodI : I = ∏ i : A, (m (.inl i)).ker :=
    marked_product π (fun i : A => m (.inl i)) (fun i => hm (.inl i)) hLeft
  have hprodJ : J = ∏ i : B, (m (.inr i)).ker :=
    marked_product π (fun i : B => m (.inr i)) (fun i => hm (.inr i)) hRight
  have hprodP : P = ∏ i : A ⊕ B, (m i).ker := marked_product π m hm hSep
  let _ : IsSeparated a := inferInstanceAs (IsSeparated I.blowupToBase)
  have hprodL : L = ∏ i : B, (q i).ker := marked_product (a ≫ π) q hqGround hqInj
  have hP : I*J=P := by rw [hprodI,hprodJ,hprodP,Fintype.prod_sum_type]
  have hL : L=J.comap a := by
    calc
      _ = ∏ i : B, (q i).ker := hprodL
      _ = ∏ i : B, (m (.inr i)).ker.comap a :=
        Finset.prod_congr rfl (fun i _ => (hq i).2.2.2.1)
      _ = (∏ i : B, (m (.inr i)).ker).comap a := (comap_prod Finset.univ _ _).symm
      _ = _ := congrArg (fun T : X.IdealSheafData => T.comap a) hprodJ.symm
  let Q : I.blowup.IdealSheafData := J.comap a
  obtain ⟨d,hd,_,_⟩ := EPI.NativeProductBlowupTower.actual_native_product_blowup_tower I J
  have hL' : L = Q.comap (Iso.refl I.blowup).hom := hL.trans (comap_id Q).symm
  have hP' : I*J = P.comap (Iso.refl X).hom := hP.trans (comap_id P).symm
  let eL : L.blowup ≅ Q.blowup := blowupIso (Iso.refl I.blowup) hL'
  let eP : (I*J).blowup ≅ P.blowup := blowupIso (Iso.refl X) hP'
  have heL : eL.hom ≫ Q.blowupToBase = L.blowupToBase :=
    (blowupIso_hom_blowupToBase (Iso.refl I.blowup) hL').trans (Category.comp_id _)
  have heP : eP.hom ≫ P.blowupToBase = (I*J).blowupToBase :=
    (blowupIso_hom_blowupToBase (Iso.refl X) hP').trans (Category.comp_id _)
  let e : L.blowup ≅ P.blowup := eL ≪≫ d ≪≫ eP
  have he : e.hom ≫ P.blowupToBase = L.blowupToBase ≫ a := by
    calc
      _ = eL.hom ≫ d.hom ≫ (eP.hom ≫ P.blowupToBase) := by
        simp only [e,Iso.trans_hom,Category.assoc]
      _ = eL.hom ≫ d.hom ≫ (I*J).blowupToBase :=
        congrArg (fun z : (I*J).blowup ⟶ X => eL.hom ≫ d.hom ≫ z) heP
      _ = eL.hom ≫ Q.blowupToBase ≫ a :=
        congrArg (fun z : Q.blowup ⟶ X => eL.hom ≫ z) hd
      _ = _ := (Category.assoc _ _ _).symm.trans
        (congrArg (fun z : L.blowup ⟶ I.blowup => z ≫ a) heL)
  have hFirst (T : X.IdealSheafData) :
      (T.comap P.blowupToBase).comap e.hom =
        (T.comap a).comap L.blowupToBase :=
    (comap_comp T e.hom P.blowupToBase).symm.trans
      ((congrArg (fun z : L.blowup ⟶ X => T.comap z) he).trans
        (comap_comp T L.blowupToBase a))
  refine ⟨q,hq,e,he,fun i => hFirst (m (.inl i)).ker,?_⟩
  intro i
  exact (hFirst (m (.inr i)).ker).trans
    (congrArg (fun T : I.blowup.IdealSheafData => T.comap L.blowupToBase) (hq i).2.2.2.1.symm)

end
end BiranII.JointOrdinary
