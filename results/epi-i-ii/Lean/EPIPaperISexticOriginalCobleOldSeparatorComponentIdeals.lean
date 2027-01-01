import EPIPaperISexticOriginalCobleOldSeparatorSections
import EPIPaperISexticOriginalCobleOldReesExceptionalChartEquation

/-! Read the two genuine component equations on the same original
separator basic open, along its canonical native section-ring map.
The source pullbacks are the already checked uncut Rees chart formulas. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.ActualPlaneChartZero
open scoped AlgebraicGeometry

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem oldSpecChart_ideal_read {Y : Scheme.{u}} (B : CommRingCat.{u})
    (a : Spec B ⟶ Y) [IsOpenImmersion a] (J : Y.IdealSheafData) (P : Ideal B)
    (h : J.comap a = Scheme.IdealSheafData.ofIdealTop (P.map (Scheme.ΓSpecIso B).inv.hom)) :
    let W : Y.affineOpens := ⟨a ''ᵁ (⊤ : (Spec B).Opens),
      (isAffineOpen_top (Spec B)).image_of_isOpenImmersion a⟩
    (J.ideal W).map (((a.appIso (⊤ : (Spec B).Opens)).hom ≫ (Scheme.ΓSpecIso B).hom).hom) = P := by
  let V : (Spec B).affineOpens := ⟨⊤, isAffineOpen_top (Spec B)⟩
  let W : Y.affineOpens := ⟨a ''ᵁ (⊤ : (Spec B).Opens), V.property.image_of_isOpenImmersion a⟩
  let b := a.appIso (⊤ : (Spec B).Opens)
  let e := (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv
  have h₁ : (J.comap a).ideal V = (J.ideal W).map b.hom.hom :=
    (Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion J a V).trans
      (Ideal.comap_symm b.commRingCatIsoToRingEquiv)
  have h₂ : (J.comap a).ideal V = P.map e.symm.toRingHom := by
    refine (congrArg (fun I : (Spec B).IdealSheafData => I.ideal V) h).trans ?_
    exact (Scheme.IdealSheafData.equivOfIsAffine (X := Spec B)).apply_symm_apply
      (P.map (Scheme.ΓSpecIso B).inv.hom)
  have hcomp : e.toRingHom.comp e.symm.toRingHom = RingHom.id (B : Type u) :=
    RingHom.ext e.apply_symm_apply
  change (J.ideal W).map (e.toRingHom.comp b.hom.hom) = P
  calc
    _ = ((J.ideal W).map b.hom.hom).map e.toRingHom :=
      (Ideal.map_map (I := J.ideal W) b.hom.hom e.toRingHom).symm
    _ = (P.map e.symm.toRingHom).map e.toRingHom :=
      congrArg (Ideal.map e.toRingHom) (h₁.symm.trans h₂)
    _ = P := by rw [Ideal.map_map, hcomp, Ideal.map_id]

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) (s : Poly₂ K)
attribute [local instance] originalCobleOldReesAffineToGlued_isOpenImmersion

private abbrev Y := OriginalCobleGluedOldArm K
private abbrev B := CommRingCat.of (OriginalCobleOldReesChartRing K t)
private abbrev a := originalCobleOldReesAffineToGlued K t
private abbrev U := originalCobleOldReesAffineOpen K t
private abbrev W := originalCobleOldSeparatorAffineOpen K t s
private abbrev α : B K t →+* Localization.Away (algebraMap (Poly₂ K) (B K t) s) := algebraMap _ _
private abbrev I := (literalSexticOriginalQuotientToPlane K).ker.comap (originalCobleGluedOldProjection K)

private theorem originalOldCut_ideal_of_spec (J : (Y K).IdealSheafData) (P : Ideal (B K t))
    (h : J.comap (a K t) =
      Scheme.IdealSheafData.ofIdealTop (P.map (Scheme.ΓSpecIso (B K t)).inv.hom)) :
    (J.ideal (W K t s)).map (originalCobleOldSeparatorSectionsEquiv K t s).toRingHom =
      P.map (α K t s) := by
  let a₀ := a K t
  let U₀ := U K t
  let e := (Scheme.ΓSpecIso (B K t)).hom
  let β : Γ(Y K,U₀.val) ⟶ B K t := originalCobleOldReesBaseSections K t
  have hb : (a₀.appIso (⊤ : (Spec (B K t)).Opens)).hom ≫ e = β :=
    congrArg (fun f => f ≫ e) (a₀.appIso_hom' ⊤)
  have hp : (J.ideal U₀).map β.hom = P :=
    (congrArg (fun f : Γ(Y K,U₀.val) ⟶ B K t => (J.ideal U₀).map f.hom) hb.symm).trans
      (oldSpecChart_ideal_read (B K t) a₀ J P h)
  exact (originalCobleOldSeparatorIdeal_readback K t s J).trans
    (congrArg (Ideal.map (α K t s)) hp)

private theorem oldCut_map_singleton {A C : Type u} [CommRing A] [CommRing C]
    (f : A →+* C) (x : A) :
    (Ideal.span (Set.singleton x)).map f = Ideal.span (Set.singleton (f x)) := by
  rw [Ideal.map_span]
  exact congrArg Ideal.span (show f '' {x} = {f x} from Set.image_singleton)

theorem originalCobleOldSeparatorExceptional_sections :
    ((originalCobleOldExceptionalIdeal K).ideal (W K t s)).map
        (originalCobleOldSeparatorSectionsEquiv K t s).toRingHom =
      Ideal.span (Set.singleton (α K t s (originalCobleOldReesChartCoeff K t))) :=
  (originalOldCut_ideal_of_spec K t s (originalCobleOldExceptionalIdeal K)
    (Ideal.span (Set.singleton (originalCobleOldReesChartCoeff K t)))
    (by rw [oldCut_map_singleton]; exact originalCobleOldReesExceptionalIdeal_on_spec_chart K t)).trans
    (oldCut_map_singleton (α K t s) (originalCobleOldReesChartCoeff K t))

theorem originalCobleOldSeparatorTotalSextic_sections :
    ((I K).ideal (W K t s)).map (originalCobleOldSeparatorSectionsEquiv K t s).toRingHom =
      Ideal.span (Set.singleton (α K t s (originalCobleOldReesSexticPullback K t))) :=
  (originalOldCut_ideal_of_spec K t s (I K)
    (Ideal.span (Set.singleton (originalCobleOldReesSexticPullback K t)))
    (originalCobleOldReesTotalSexticIdeal K t)).trans
    (oldCut_map_singleton (α K t s) (originalCobleOldReesSexticPullback K t))

end EPIPaperISexticProj.E0AlgebraicSpecialization
