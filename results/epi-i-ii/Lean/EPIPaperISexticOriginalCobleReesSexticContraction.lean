import EPIPaperISexticOriginalCobleReesLocalizedSextic
import EPIPaperISexticOriginalCobleReesStrictTransformLocalization

/-! Principal equation on actual punctured sections, followed by
contraction on the original old Rees affine open. No division by an
exceptional equation, saturation calculation or Cartier claim here. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory Opposite BiranII
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalCobleOldReesLocalizedToPuncture_isOpenImmersion

universe u

private theorem mapIdeal_appLE_top {X Y : Scheme.{u}} (z : X ⟶ Y)
    [IsOpenImmersion z] (hX : IsAffineOpen (⊤ : X.Opens)) (J : Y.IdealSheafData)
    (U : Y.affineOpens) (hU : z ''ᵁ (⊤ : X.Opens) = U.val)
    (h : (⊤ : X.Opens) ≤ z ⁻¹ᵁ U.val) :
    (J.ideal U).map (z.appLE U.val ⊤ h).hom = (J.comap z).ideal ⟨⊤, hX⟩ := by
  let V : Y.affineOpens := ⟨z ''ᵁ (⊤ : X.Opens), hX.image_of_isOpenImmersion z⟩
  have hUV : U = V := Subtype.ext hU.symm
  subst U
  let e := z.appIso (⊤ : X.Opens)
  have hh : e.hom = z.appLE V.val ⊤ h := z.appIso_hom' ⊤
  calc
    _ = (J.ideal V).map e.hom.hom :=
      congrArg (fun k : Γ(Y,V.val) ⟶ Γ(X,⊤) => (J.ideal V).map k.hom) hh.symm
    _ = _ := ((Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion J z ⟨⊤, hX⟩).trans
      (Ideal.comap_symm (I := J.ideal V) e.commRingCatIsoToRingEquiv)).symm

private theorem originalOfIdealTop_at_topSpec (A : CommRingCat.{u})
    (P : Ideal Γ(Spec A, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop P).ideal ⟨⊤, isAffineOpen_top (Spec A)⟩ = P := by
  let X := Spec A
  let f : (⊤ : X.Opens) ⟶ ⊤ := homOfLE le_rfl
  have hf : f = 𝟙 (⊤ : X.Opens) := Subsingleton.elim _ _
  rw [Scheme.IdealSheafData.ofIdealTop_ideal]
  change P.map (X.presheaf.map f.op).hom = P
  rw [hf, op_id]
  let C := Γ(X, (⊤ : X.Opens))
  have hId : X.presheaf.map (𝟙 (op (⊤ : X.Opens))) = 𝟙 C :=
    X.presheaf.map_id (op (⊤ : X.Opens))
  have hIdHom : (X.presheaf.map (𝟙 (op (⊤ : X.Opens)))).hom = RingHom.id (C : Type u) :=
    congrArg (fun f₀ : C ⟶ C => f₀.hom) hId
  rw [hIdHom, Ideal.map_id]

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable (t : actualReesIndex (OriginalCobleOldCoordinateCenter K))

theorem originalCobleOldReesPunctureSexticIdeal_map_eq :
    (originalCobleOldReesPunctureSexticIdeal K t).map
        (originalCobleOldReesLocalizedSections K t).hom =
      (Ideal.span (Set.singleton (originalCobleOldReesSexticPullback K t))).map
        (originalCobleOldReesLocalizationMap K t) := by
  let U := (originalCobleOldPuncturedOpen K).toScheme
  let A := OriginalCobleOldReesChartRing K t
  let B := CommRingCat.of (OriginalCobleOldReesChartLocalized K t)
  let X := Spec B
  let z := originalCobleOldReesLocalizedToPuncture K t
  let J : U.IdealSheafData := (((literalSexticOriginalQuotientToPlane K).ker.comap
    (originalCobleGluedOldProjection K)).comap (originalCobleOldPuncturedLeg K))
  let W : U.affineOpens :=
      ⟨originalCobleOldPuncturedLeg K ⁻¹ᵁ originalCobleOldReesAffineImage K t,
        originalCobleOldReesAffinePuncture_isAffine K t⟩
  let O : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  let ρ : A →+* B := originalCobleOldReesLocalizationMap K t
  let P : Ideal B := (Ideal.span (Set.singleton (originalCobleOldReesSexticPullback K t))).map ρ
  let e := (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv
  have hW : z ''ᵁ (⊤ : X.Opens) = W.val := originalCobleOldReesLocalized_image K t
  have ht : (⊤ : X.Opens) ≤ z ⁻¹ᵁ W.val :=
    (z.preimage_image_eq ⊤).ge.trans (z.preimage_mono hW.le)
  have hA : (J.ideal W).map (z.appLE W.val ⊤ ht).hom = (J.comap z).ideal O :=
    mapIdeal_appLE_top z O.property J W hW ht
  have hB : (J.comap z).ideal O = P.map e.symm.toRingHom :=
    (congrArg (fun I : X.IdealSheafData => I.ideal O)
      (originalCobleOldReesLocalizedSextic_comap K t)).trans
        (originalOfIdealTop_at_topSpec B (P.map e.symm.toRingHom))
  change (J.ideal W).map (e.toRingHom.comp (z.appLE W.val ⊤ ht).hom) = P
  calc
    _ = ((J.ideal W).map (z.appLE W.val ⊤ ht).hom).map e.toRingHom :=
      (Ideal.map_map (I := J.ideal W) (z.appLE W.val ⊤ ht).hom e.toRingHom).symm
    _ = (P.map e.symm.toRingHom).map e.toRingHom :=
      congrArg (Ideal.map e.toRingHom) (hA.trans hB)
    _ = P := by
      have hcomp : e.toRingHom.comp e.symm.toRingHom = RingHom.id (B : Type u) :=
        RingHom.ext e.apply_symm_apply
      rw [Ideal.map_map, hcomp, Ideal.map_id]

theorem originalCobleOldReesStrictTransformIdeal_contract_total :
    ((originalCobleStrictTransformIdeal K).ideal (originalCobleOldReesAffineOpen K t)).map
        (originalCobleOldReesBaseSections K t).hom =
      ((Ideal.span (Set.singleton (originalCobleOldReesSexticPullback K t))).map
        (originalCobleOldReesLocalizationMap K t)).comap
          (originalCobleOldReesLocalizationMap K t) :=
  (originalCobleOldReesStrictTransformIdeal_localization_contract K t).trans
    (congrArg (Ideal.comap (originalCobleOldReesLocalizationMap K t))
      (originalCobleOldReesPunctureSexticIdeal_map_eq K t))

end EPIPaperISexticProj.E0AlgebraicSpecialization
