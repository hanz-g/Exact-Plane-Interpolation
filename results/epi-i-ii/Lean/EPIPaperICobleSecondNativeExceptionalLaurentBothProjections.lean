import EPIPaperICobleSecondNativeExceptionalLaurentChartComparison
import EPIPaperICobleSecondNativeExceptionalLaurentRightArrow
import EPIPaperICobleSecondNativeExceptionalFibreOverlapCartesian

/-! Both projections of the *same* Laurent description of the actual
exceptional intersection: standard D(X) on the left and literal
Laurent inversion on the right. The proof uses the genuine native
reduced overlap, then cancels its actual first open immersion. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open scoped Polynomial
universe u

private theorem specComp_three {B P T C : Type u}
    [CommRing B] [CommRing P] [CommRing T] [CommRing C]
    (e : B →+* P) (a : P →+* T) (q : T →+* C) (l : B →+* C)
    (h : q.comp (a.comp e) = l) :
    (Spec.map (CommRingCat.ofHom q) ≫ Spec.map (CommRingCat.ofHom a)) ≫
      Spec.map (CommRingCat.ofHom e) = Spec.map (CommRingCat.ofHom l) := by
  let e' := CommRingCat.ofHom e
  let a' := CommRingCat.ofHom a
  let q' := CommRingCat.ofHom q
  let l' := CommRingCat.ofHom l
  have hh : e' ≫ a' ≫ q' = l' := CommRingCat.hom_ext h
  calc
    _ = Spec.map (a' ≫ q') ≫ Spec.map e' :=
      congrArg (fun z : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of P) =>
        z ≫ Spec.map e') (Spec.map_comp a' q').symm
    _ = Spec.map (e' ≫ a' ≫ q') := (Spec.map_comp e' (a' ≫ q')).symm
    _ = _ := congrArg (fun z : CommRingCat.of B ⟶ CommRingCat.of C => Spec.map z) hh

variable {A : Type u} [CommRing A] (I : Ideal A) (t s : actualReesIndex I)

theorem nativeExceptionalFibre_intersection_bothLaurentProjections
    (e : nativeExceptionalChartRing I t ≃+* (A ⧸ I)[X])
    (f : nativeExceptionalChartRing I s ≃+* (A ⧸ I)[X])
    (he : ∀ c : A ⧸ I, e (nativeExceptionalChartBase I t c) = Polynomial.C c)
    (hf : ∀ c : A ⧸ I, f (nativeExceptionalChartBase I s c) = Polynomial.C c)
    (heX : e (nativeExceptionalChartQuotient I t (reesChartRatio I t s)) = Polynomial.X)
    (hfX : f (nativeExceptionalChartQuotient I s (reesChartRatio I s t)) = Polynomial.X) :
    let P := (A ⧸ I)[X]
    let T := Localization.Away (Polynomial.X : P)
    ∃ k : Spec (CommRingCat.of T) ≅
      pullback (nativeExceptionalFibreChart I t) (nativeExceptionalFibreChart I s),
      k.hom ≫ pullback.fst (nativeExceptionalFibreChart I t) (nativeExceptionalFibreChart I s) =
        Spec.map (CommRingCat.ofHom (algebraMap P T)) ≫ Spec.map (CommRingCat.ofHom e.toRingHom) ∧
      k.hom ≫ pullback.snd (nativeExceptionalFibreChart I t) (nativeExceptionalFibreChart I s) =
        Spec.map (CommRingCat.ofHom (exceptionalLaurentInverse (A ⧸ I))) ≫
          Spec.map (CommRingCat.ofHom f.toRingHom) := by
  let R := A ⧸ I
  let P := R[X]
  let T := Localization.Away (Polynomial.X : P)
  let C := reesOverlap I t s ⧸ nativeExceptionalOverlapIdeal I t s
  let a : P →+* T := algebraMap P T
  let b : P →+* T := exceptionalLaurentInverse R
  let l := nativeExceptionalOverlapLeft I t s
  let r := nativeExceptionalOverlapRight I t s
  let ft := nativeExceptionalFibreChart I t
  let fs := nativeExceptionalFibreChart I s
  let L := Spec.map (CommRingCat.ofHom a) ≫ Spec.map (CommRingCat.ofHom e.toRingHom)
  let R' := Spec.map (CommRingCat.ofHom b) ≫ Spec.map (CommRingCat.ofHom f.toRingHom)
  obtain ⟨k,hk⟩ := nativeExceptionalFibre_intersection_laurentChart I t s e heX
  obtain ⟨q,hL,hR⟩ := nativeExceptionalOverlap_laurent_rightArrow I t s e f he hf heX hfX
  let m : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of T) := Spec.map (CommRingCat.ofHom q)
  have hQL : q.comp (a.comp e.toRingHom) = l := by
    apply RingHom.ext
    intro z
    change q (a (e z)) = l z
    exact (RingHom.congr_fun hL (e z)).trans (congrArg l (e.symm_apply_apply z))
  have hQR : q.comp (b.comp f.toRingHom) = r := by
    apply RingHom.ext
    intro z
    change q (b (f z)) = r z
    exact (RingHom.congr_fun hR (f z)).trans (congrArg r (f.symm_apply_apply z))
  have hLeft : m ≫ L = Spec.map (CommRingCat.ofHom l) :=
    (Category.assoc _ _ _).symm.trans (specComp_three e.toRingHom a q l hQL)
  have hRight : m ≫ R' = Spec.map (CommRingCat.ofHom r) :=
    (Category.assoc _ _ _).symm.trans (specComp_three f.toRingHom b q r hQR)
  let H := (nativeExceptionalFibreOverlap_cartesian I t s).flip
  let i : Spec (CommRingCat.of C) ≅ pullback ft fs := H.isoPullback
  have hFst : i.hom ≫ pullback.fst ft fs = Spec.map (CommRingCat.ofHom l) := H.isoPullback_hom_fst
  have hSnd : i.hom ≫ pullback.snd ft fs = Spec.map (CommRingCat.ofHom r) := H.isoPullback_hom_snd
  have hkInv : k.inv ≫ L = pullback.fst ft fs :=
    (congrArg (fun z => k.inv ≫ z) hk.symm).trans (k.inv_hom_id_assoc _)
  have hMono : Mono L := by
    let eIso := (e.toCommRingCatIso).isIso_hom
    have : IsIso (CommRingCat.ofHom e.toRingHom) := eIso
    change Mono (Spec.map (CommRingCat.ofHom a) ≫ Spec.map (CommRingCat.ofHom e.toRingHom))
    infer_instance
  have hSame : m = i.hom ≫ k.inv := by
    apply (cancel_mono L).mp
    exact hLeft.trans (hFst.symm.trans
      ((congrArg (fun z => i.hom ≫ z) hkInv).symm.trans (Category.assoc _ _ _).symm))
  have hSnd' : k.inv ≫ R' = pullback.snd ft fs := by
    apply (cancel_epi i.hom).mp
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun z => z ≫ R') hSame.symm).trans (hRight.trans hSnd.symm))
  exact ⟨k,hk, (congrArg (fun z => k.hom ≫ z) hSnd'.symm).trans (k.hom_inv_id_assoc _)⟩

end EPIPaperI.CobleSecondBlowupChart
