import EPIPaperISexticOriginalCobleOldReesTrueResidualFrame
import EPIPaperISexticOriginalCobleStrictTransformAChart
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-! The true old Γ ideal on the native conductor chart is the kernel of the
actual coefficient map to SrcA. In particular, this is not a pullback of the
ideal as an ideal of SrcA (which would be zero). -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open AlgebraicGeometry.Scheme.IdealSheafData
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev J := OriginalCobleOldCoordinateCenter K
variable (t : actualReesIndex (J K))
private abbrev B := CommRingCat.of (actualReesChart (J K) t)
private abbrev T := Spec (B K t)
private abbrev G := Γ(T K t,⊤)

abbrev originalCobleOldReesGammaIdealOnChart : Ideal (G K t) :=
  ((originalCobleStrictTransformIdeal K).comap (originalCobleOldReesAffineToGlued K t)).ideal
    ⟨⊤,isAffineOpen_top (T K t)⟩

variable (hn : originalCobleAffineNormalizationFromPlane K t.val ≠ 0)
variable (hp : (J K).map (originalCobleAffineNormalizationFromPlane K) =
  Ideal.span (Set.singleton (originalCobleAffineNormalizationFromPlane K t.val)))

abbrev originalCobleOldReesGammaCoeff : G K t →+* SrcA K :=
  (originalCobleConductorReesChartRingHom K t hn hp).comp (Scheme.ΓSpecIso (B K t)).hom.hom

theorem originalCobleOldReesGammaCoeff_ker :
    originalCobleOldReesGammaIdealOnChart K t =
      RingHom.ker (originalCobleOldReesGammaCoeff K t hn hp) := by
  let β := originalCobleOldLeftEmbedding K
  let c := originalCobleOldReesAffineToLeft K t
  let D := originalCobleStrictTransformIdeal K
  let e := Scheme.ΓSpecIso (B K t)
  let φ : B K t ⟶ CommRingCat.of (SrcA K) :=
    CommRingCat.ofHom (originalCobleConductorReesChartRingHom K t hn hp)
  let X := Spec (CommRingCat.of (SrcA K))
  let n : X ⟶ OriginalCobleOldLeftReesArm K := originalCobleConductorNormalizationToLeft K t hn hp
  let f : X ⟶ T K t := Spec.map φ
  let _ : IsOpenImmersion c :=
    inferInstanceAs (IsOpenImmersion (Proj.awayι (ReesG (J K)) (actualReesMonomial (J K) t)
      (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) Nat.zero_lt_one))
  let _ : IsClosedImmersion n := originalCobleConductorNormalizationToLeft_isClosedImmersion K t hn hp
  let U : (T K t).affineOpens := ⟨⊤,isAffineOpen_top (T K t)⟩
  have H : IsPullback f (𝟙 X) c n := IsPullback.of_vert_isIso_mono
    ⟨show f ≫ c = (𝟙 X) ≫ n from (Category.id_comp n).symm⟩
  have hD : D.comap (c ≫ β) = n.ker.comap c :=
    (comap_comp D c β).trans (congrArg (fun I => I.comap c)
      (originalCobleConductorLeft_kernel_eq_strict_restriction K t hn hp))
  have hU : (D.comap (c ≫ β)).ideal U = f.ker.ideal U :=
    (congrArg (fun I : (T K t).IdealSheafData => I.ideal U) hD).trans
      ((ideal_comap_of_isOpenImmersion n.ker c U).trans
        (Scheme.ker_ideal_of_isPullback_of_isOpenImmersion n f (𝟙 X) c H U).symm)
  have hSpec : f.ker.ideal U = (RingHom.ker φ.hom).map e.inv.hom :=
    Scheme.Hom.ker_Spec_map_ideal_top φ
  exact hU.trans (hSpec.trans
    ((Ideal.comap_symm e.symm.commRingCatIsoToRingEquiv).symm.trans (RingHom.comap_ker _ _)))

theorem originalCobleOldReesGammaCoeff_surjective :
    Function.Surjective (originalCobleOldReesGammaCoeff K t hn hp) :=
  (originalCobleConductorReesChartRingHom_surjective K t hn hp).comp
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (B K t)).hom).2

def originalCobleOldReesGammaQuotient :
    G K t ⧸ originalCobleOldReesGammaIdealOnChart K t ≃+* SrcA K :=
  (Ideal.quotEquivOfEq (originalCobleOldReesGammaCoeff_ker K t hn hp)).trans
    (RingHom.quotientKerEquivOfSurjective (originalCobleOldReesGammaCoeff_surjective K t hn hp))

theorem originalCobleOldReesGammaQuotient_read (x : G K t) :
    originalCobleOldReesGammaQuotient K t hn hp
        (Ideal.Quotient.mk (originalCobleOldReesGammaIdealOnChart K t) x) =
      originalCobleOldReesGammaCoeff K t hn hp x := by
  simp only [originalCobleOldReesGammaQuotient, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

end EPIPaperISexticProj.E0AlgebraicSpecialization
