import EPIPaperICriticalActualMarkedCutSecondOrder
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.TensorProduct.Quotient

/-! The actual two-sided closed-cut square for the same relative Rees
chart. Use the pinned tensor quotient equivalence, not another general
quotient pushout construction. -/
namespace EPIPaperI.CriticalActualRelativeReesSecondBase
open EPIPaperI.CriticalActualRelativeTenMarkCenter EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualMarkedCutSecondOrder
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry TensorProduct

noncomputable section
universe u
variable {k : Type u} [Field k]

theorem actual_cut_second_base_ring_pushout (p : Marks k) (i : Fin 10) (a : Fin 2) :
    IsPushout (CommRingCat.ofHom (cutBaseMap p i a))
      (CommRingCat.ofHom (Ideal.Quotient.mk (baseSecondIdeal k)))
      (CommRingCat.ofHom (Ideal.Quotient.mk (cutSecondIdeal p i a)))
      (CommRingCat.ofHom (baseToCutSecond p i a)) := by
  let A := Base k
  let B := Cut p i a
  let I := baseSecondIdeal k
  let J := cutSecondIdeal p i a
  let f : A →+* B := cutBaseMap p i a
  let g : A ⧸ I →+* B ⧸ J := baseToCutSecond p i a
  let _ : Algebra A B := f.toAlgebra
  let T := B ⊗[A] (A ⧸ I)
  let l : B →ₐ[A] T := Algebra.TensorProduct.includeLeft
  let r : (A ⧸ I) →ₐ[A] T := Algebra.TensorProduct.includeRight
  have hI : I.map (algebraMap A B) = J := by
    change (Ideal.span {(parameter k)^2}).map f = Ideal.span {(f (parameter k))^2}
    rw [Ideal.map_span, Set.image_singleton, map_pow]
  let eqJ : B ⧸ J ≃+* B ⧸ I.map (algebraMap A B) := Ideal.quotEquivOfEq hI.symm
  let eqT : (B ⧸ (I.map (algebraMap A B))) ≃ₐ[B] T :=
    Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I
  let e : B ⧸ J ≃+* T := eqJ.trans eqT.toRingEquiv
  have hL (b : B) : e (Ideal.Quotient.mk J b) = l b := by
    change eqT (eqJ (Ideal.Quotient.mk J b)) = b ⊗ₜ[A] (1 : A ⧸ I)
    have hq : eqJ (Ideal.Quotient.mk J b) =
        Ideal.Quotient.mk (I.map (algebraMap A B)) b := by
      exact Ideal.quotEquivOfEq_mk hI.symm b
    exact (congrArg eqT hq).trans (Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk B I b)
  have hR (v : A ⧸ I) : e (g v) = r v := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective v
    have hg : g (Ideal.Quotient.mk I z) = Ideal.Quotient.mk J (f z) := rfl
    exact (congrArg e hg).trans ((hL (f z)).trans
      ((l.commutes z).trans (r.commutes z).symm))
  have hc := CommRingCat.isPushout_tensorProduct A B (A ⧸ I)
  change IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom (Ideal.Quotient.mk I))
    (CommRingCat.ofHom (Ideal.Quotient.mk J)) (CommRingCat.ofHom g)
  refine hc.of_iso' (Iso.refl _) (Iso.refl _) (Iso.refl _) e.toCommRingCatIso
    ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · rw [Iso.refl_hom, Category.id_comp]
    exact CommRingCat.hom_ext (RingHom.ext fun x => (hL x).symm)
  · rw [Iso.refl_hom, Category.id_comp]
    exact CommRingCat.hom_ext (RingHom.ext fun x => (hR x).symm)

theorem actual_cut_second_base_cartesian (p : Marks k) (i : Fin 10) (a : Fin 2) :
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (cutSecondIdeal p i a))))
      (Spec.map (CommRingCat.ofHom (baseToCutSecond p i a)))
      (Spec.map (CommRingCat.ofHom (cutBaseMap p i a)))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (baseSecondIdeal k)))) :=
  AlgebraicGeometry.isPullback_SpecMap_of_isPushout _ _ _ _ (actual_cut_second_base_ring_pushout p i a)

end
end EPIPaperI.CriticalActualRelativeReesSecondBase
