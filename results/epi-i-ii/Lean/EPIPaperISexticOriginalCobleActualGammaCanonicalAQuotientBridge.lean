import EPIPaperISexticOriginalCobleActualGammaAffineQuotientScalar
import EPIPaperISexticOriginalCobleOldReesGammaACoefficient

/-! The generic actual Γ affine quotient for the native conductor chart is
literally the earlier normalization A quotient. This identifies the maps
to both original Γ and the actual ambient old Rees chart, and the scalar
readbacks agree. It is not just an abstract isomorphism of affine schemes. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable (t : actualReesIndex (OriginalCobleOldCoordinateCenter K))
variable (hn : originalCobleAffineNormalizationFromPlane K t.val ≠ 0)
variable (hp : (OriginalCobleOldCoordinateCenter K).map (originalCobleAffineNormalizationFromPlane K) =
  Ideal.span (Set.singleton (originalCobleAffineNormalizationFromPlane K t.val)))

private abbrev J := OriginalCobleOldCoordinateCenter K
private abbrev B := CommRingCat.of (actualReesChart (J K) t)
private abbrev T := Spec (B K t)
private abbrev A := CommRingCat.of (SrcA K)
private abbrev a := originalCobleOldReesAffineToGlued K t
private abbrev ι := originalCobleActualStrictTransformInclusion K
private abbrev g := originalCobleGammaConormalAChart K
private abbrev c := originalCobleOldReesAffineToLeft K t
private abbrev b := originalCobleOldLeftEmbedding K
private abbrev φ := CommRingCat.ofHom (originalCobleConductorReesChartRingHom K t hn hp)
private abbrev v := Spec.map (φ K t hn hp)
private abbrev n := originalCobleConductorNormalizationToLeft K t hn hp

theorem originalCobleActualGammaCanonicalA_native_carte :
    IsPullback (v K t hn hp) (g K) (a K t) (ι K) := by
  let _ : IsOpenImmersion (c K t) :=
    inferInstanceAs (IsOpenImmersion (Proj.awayι (ReesG (J K)) (actualReesMonomial (J K) t)
      (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) Nat.zero_lt_one))
  have hSmall : IsPullback (v K t hn hp) (𝟙 (Spec (A K))) (c K t) (n K t hn hp) :=
    IsPullback.of_vert_isIso_mono
      ⟨show (v K t hn hp) ≫ (c K t) = (𝟙 _) ≫ n K t hn hp from (Category.id_comp _).symm⟩
  have hLeft : IsPullback (n K t hn hp)
      (originalCobleConductorNormalizationToStrictTransform K t hn hp) (b K) (ι K) :=
    originalCobleConductorNormalizationToStrictTransform_left_cartesian K t hn hp
  have hG : originalCobleConductorNormalizationToStrictTransform K t hn hp = g K :=
    originalCobleConductorNormalizationToStrictTransform_eq_canonicalA K t hn hp
  exact (congrArg (fun w => IsPullback (v K t hn hp) w (a K t) (ι K))
    ((Category.id_comp _).trans hG)).mp (hSmall.paste_vert hLeft)

private abbrev U := OriginalCobleActualGammaInAffine K (a K t)
private abbrev u := originalCobleActualGammaInAffineInclusion K (a K t)
private abbrev w := originalCobleActualGammaInAffineToGamma K (a K t)

def originalCobleActualGammaCanonicalA_quotientIso : Spec (A K) ≅ U K t :=
  (originalCobleActualGammaCanonicalA_native_carte K t hn hp).isoPullback ≪≫
    (originalCobleActualGammaInAffine_cartesian K (a K t)).isoPullback.symm

theorem originalCobleActualGammaCanonicalA_quotientIso_fst :
    (originalCobleActualGammaCanonicalA_quotientIso K t hn hp).hom ≫ u K t =
      v K t hn hp := by
  let H := originalCobleActualGammaCanonicalA_native_carte K t hn hp
  let P := originalCobleActualGammaInAffine_cartesian K (a K t)
  let f := pullback.fst (a K t) (ι K)
  have hf : P.isoPullback.inv ≫ u K t = f :=
    (congrArg (fun z => P.isoPullback.inv ≫ z) P.isoPullback_hom_fst.symm).trans
      (P.isoPullback.inv_hom_id_assoc f)
  change (H.isoPullback.hom ≫ P.isoPullback.inv) ≫ u K t = _
  exact (Category.assoc _ _ _).trans ((congrArg (fun z => H.isoPullback.hom ≫ z) hf).trans
    H.isoPullback_hom_fst)

theorem originalCobleActualGammaCanonicalA_quotientIso_snd :
    (originalCobleActualGammaCanonicalA_quotientIso K t hn hp).hom ≫ w K t = g K := by
  let H := originalCobleActualGammaCanonicalA_native_carte K t hn hp
  let P := originalCobleActualGammaInAffine_cartesian K (a K t)
  let f := pullback.snd (a K t) (ι K)
  have hf : P.isoPullback.inv ≫ w K t = f :=
    (congrArg (fun z => P.isoPullback.inv ≫ z) P.isoPullback_hom_snd.symm).trans
      (P.isoPullback.inv_hom_id_assoc f)
  change (H.isoPullback.hom ≫ P.isoPullback.inv) ≫ w K t = _
  exact (Category.assoc _ _ _).trans ((congrArg (fun z => H.isoPullback.hom ≫ z) hf).trans
    H.isoPullback_hom_snd)

theorem originalCobleActualGammaCanonicalA_quotient_read (x : Γ(T K t,⊤)) :
    let I := originalCobleOldReesGammaIdealOnChart K t
    let y := Ideal.Quotient.mk I x
    let e := originalCobleActualGammaCanonicalA_quotientIso K t hn hp
    (Scheme.ΓSpecIso (A K)).hom
        (e.hom.appTop (originalCobleActualGammaInAffineQuotient K (a K t) y)) =
      originalCobleOldReesGammaQuotient K t hn hp y := by
  let I := originalCobleOldReesGammaIdealOnChart K t
  let y := Ideal.Quotient.mk I x
  let e := originalCobleActualGammaCanonicalA_quotientIso K t hn hp
  let ξ := Scheme.ΓSpecIso (A K)
  let q := originalCobleActualGammaInAffineQuotient K (a K t)
  have hq : q y = (u K t).appTop x :=
    originalCobleActualGammaInAffineQuotient_read K (a K t) x
  have hc : (u K t).appTop ≫ e.hom.appTop = (v K t hn hp).appTop :=
    (Scheme.Hom.comp_appTop e.hom (u K t)).symm.trans
      (congrArg Scheme.Hom.appTop (originalCobleActualGammaCanonicalA_quotientIso_fst K t hn hp))
  have hmap : ((v K t hn hp).appTop ≫ ξ.hom) x =
      originalCobleOldReesGammaCoeff K t hn hp x :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (φ K t hn hp)) x
  change ξ.hom (e.hom.appTop (q y)) = _
  exact (congrArg (fun z => ξ.hom (e.hom.appTop z)) hq).trans
    ((congrArg (fun z => ξ.hom z) (ConcreteCategory.congr_hom hc x)).trans
      (hmap.trans (originalCobleOldReesGammaQuotient_read K t hn hp x).symm))

end EPIPaperISexticProj.E0AlgebraicSpecialization
