import EPIPaperICriticalActualRelativeReesSecondWeightedSheaf

/-! Move the true affine chart computation back to the actual open of the
original square-zero relative Rees scheme. The ambient section here is the
original pulled polynomial in the structure sheaf; no projective twist
comparison is built into this statement. -/
namespace EPIPaperI.CriticalActualRelativeReesSecondPolynomialIdealOpen
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open EPIPaperI.CriticalActualRelativeTenMarkCenter EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualMarkedCutSecondOrder EPIPaperI.CriticalActualRelativeReesSecondOpenChart
open EPIPaperI.CriticalActualRelativeReesSecondAmbientPolynomial
open EPIPaperI.CriticalActualRelativeReesSecondWeightedSheaf
open scoped AlgebraicGeometry

noncomputable section
universe u
variable {k : Type u} [Field k]

abbrev secondCutImage (p : Marks k) (i : Fin 10) (a : Fin 2) :
    (OriginalReesSecond p).Opens :=
  let _ : IsOpenImmersion (originalCutSecondOpenMap p i a) :=
    original_cut_secondOpenMap_isOpenImmersion p i a
  (originalCutSecondOpenMap p i a) ''ᵁ
    (⊤ : (Spec (CommRingCat.of (CutSecond p i a))).Opens)

def secondCutSectionsIso (p : Marks k) (i : Fin 10) (a : Fin 2) :
    Γ(OriginalReesSecond p, secondCutImage p i a) ≅
      Γ(Spec (CommRingCat.of (CutSecond p i a)), ⊤) :=
  let _ : IsOpenImmersion (originalCutSecondOpenMap p i a) :=
    original_cut_secondOpenMap_isOpenImmersion p i a
  (originalCutSecondOpenMap p i a).appIso ⊤

theorem original_second_polynomial_restrict_appIso
    (p : Marks k) (i : Fin 10) (a : Fin 2) :
    originalSecondPolynomialSection p ≫
      (OriginalReesSecond p).presheaf.map (homOfLE
        (show secondCutImage p i a ≤ ⊤ from le_top)).op ≫ (secondCutSectionsIso p i a).hom =
      CommRingCat.ofHom
        ((Ideal.Quotient.mk (cutSecondIdeal p i a)).comp (cutCoeff p i a)) ≫
          (Scheme.ΓSpecIso (CommRingCat.of (CutSecond p i a))).inv := by
  let j := originalCutSecondOpenMap p i a
  let _ : IsOpenImmersion j := original_cut_secondOpenMap_isOpenImmersion p i a
  let U : (Spec (CommRingCat.of (CutSecond p i a))).Opens := ⊤
  let W := secondCutImage p i a
  let ι : W ⟶ ⊤ := homOfLE le_top
  have hpre : U ≤ j ⁻¹ᵁ W := (j.preimage_image_eq U).ge
  have hIso : (secondCutSectionsIso p i a).hom = j.appLE W U hpre := by
    change (j.appIso U).hom = _
    rw [j.appIso_hom']
  have hTop : j.appLE ⊤ U le_top = j.appTop := j.appLE_eq_app
  have hres : (OriginalReesSecond p).presheaf.map ι.op ≫ j.appLE W U hpre =
      j.appLE ⊤ U le_top := j.map_appLE hpre ι.op
  change originalSecondPolynomialSection p ≫
    ((OriginalReesSecond p).presheaf.map ι.op ≫ (secondCutSectionsIso p i a).hom) = _
  rw [hIso, hres, hTop]
  exact originalSecondPolynomialSection_readback p i a

theorem original_second_polynomial_mem_actual_weighted_open_iff
    (p : Marks k) (i : Fin 10) (a : Fin 2) (n : Fin 10 → ℕ) (F : Plane k) :
    (OriginalReesSecond p).presheaf.map
      (homOfLE (show secondCutImage p i a ≤ ⊤ from le_top)).op
        ((originalSecondPolynomialSection p).hom F) ∈
          (originalSecondWeightedSheaf p n).sections (secondCutImage p i a) ↔
      Ideal.Quotient.mk (cutSecondIdeal p i a) (cutCoeff p i a F) ∈
        Ideal.span {((Ideal.Quotient.mk (cutSecondIdeal p i a))
          (cutCoeff p i a (axis p i a))) ^ n i} := by
  let X := Spec (CommRingCat.of (CutSecond p i a))
  let Y := OriginalReesSecond p
  let j : X ⟶ Y := originalCutSecondOpenMap p i a
  let _ : IsOpenImmersion j := original_cut_secondOpenMap_isOpenImmersion p i a
  let U : X.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let W : Y.affineOpens := ⟨j ''ᵁ U.val, U.property.image_of_isOpenImmersion j⟩
  let J := originalSecondWeightedSheaf p n
  let E := secondCutSectionsIso p i a
  let e := (Scheme.ΓSpecIso (CommRingCat.of (CutSecond p i a))).inv
  let ι : W.val ⟶ ⊤ := homOfLE le_top
  let z : Γ(Y, W.val) := (Y.presheaf.map ι.op).hom ((originalSecondPolynomialSection p).hom F)
  let SF := Ideal.Quotient.mk (cutSecondIdeal p i a) (cutCoeff p i a F)
  let S : Ideal (CutSecond p i a) := Ideal.span
    {((Ideal.Quotient.mk (cutSecondIdeal p i a)) (cutCoeff p i a (axis p i a))) ^ n i}
  have hTransport : (J.comap j).sections U.val = (J.sections W.val).map E.hom.hom :=
    ((J.comap j).sections_eq_ideal U).trans
      ((Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion J j U).trans
        ((Ideal.comap_symm (j.appIso U.val).commRingCatIsoToRingEquiv).trans
          (congrArg (Ideal.map E.hom.hom) (J.sections_eq_ideal W).symm)))
  have hz : E.hom.hom z = e.hom SF :=
    congrArg (fun r : CommRingCat.of (Plane k) ⟶ Γ(X, ⊤) => r.hom F)
      (original_second_polynomial_restrict_appIso p i a)
  have hS : (J.comap j).sections U.val = S.map e.hom :=
    (congrArg (fun A : X.IdealSheafData => A.sections U.val)
      (actual_second_cut_weighted_sheaf_eq p i a n)).trans
      (Scheme.IdealSheafData.sections_ofIdealTop_top _)
  change z ∈ J.sections W.val ↔ SF ∈ S
  have h₁ : z ∈ J.sections W.val ↔ E.hom.hom z ∈ (J.comap j).sections U.val := by
    rw [hTransport]
    change z ∈ J.sections W.val ↔
      z ∈ ((J.sections W.val).map E.hom.hom).comap E.hom.hom
    rw [Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso E.hom)]
  exact h₁.trans (by
    rw [hz, hS]
    change SF ∈ (S.map e.hom).comap e.hom ↔ SF ∈ S
    rw [Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso e)])

end
end EPIPaperI.CriticalActualRelativeReesSecondPolynomialIdealOpen
