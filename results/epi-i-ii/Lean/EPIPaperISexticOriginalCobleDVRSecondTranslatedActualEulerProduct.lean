import EPIPaperISexticOriginalCobleDVRActualTranslatedEulerCoverGlue
import EPIPaperISexticOriginalCobleDVRActualGammaATranslatedSeamEulerGraph
import EPIPaperISexticOriginalCobleDVRActualGammaATranslatedFiniteEulerLocalCompatibility
import EPIPaperISexticOriginalCobleDVRSecondActualEulerBinaryProductIso

/-! The shifted actual W has the two original product projections
once the already specified physical mixed reference equality is
proved. The original Γ_A closed seam then has the literal (y+1)²
polynomial scheme arrow; no unshifted W is substituted. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualTranslatedEulerCechArc K (1 : K)
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev q := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev e := originalCobleStrictTransformIsoSource K
private abbrev s := originalCobleDVRSecondCentralGammaToW K (v K)
private abbrev D := OriginalCobleDVRActualGammaATranslatedEulerFrameData K
variable (A : D K) (Q : OriginalCobleDVRActualGammaATranslatedReferenceOrderedData K A)
variable (hm : OriginalCobleDVRActualTranslatedEulerMixedReferenceAgreement K A Q)
private abbrev pz := originalCobleDVRActualTranslatedEulerProjection K A Q hm

abbrev originalCobleDVRSecondTranslatedActualEulerBaseProjection : W K ⟶ standardBinaryProj K :=
  q K≫(e K).hom

theorem originalCobleDVRSecondTranslatedActualEulerBinaryProduct_cartesian :
    IsPullback (originalCobleDVRSecondTranslatedActualEulerBaseProjection K) (pz K A Q hm)
      (standardBinaryProjection K) (standardBinaryProjection K) :=
  (originalCobleDVRActualTranslatedEulerProjection_cartesian K A Q hm).of_iso (Iso.refl _) (e K) (Iso.refl _) (Iso.refl _)
    (Category.id_comp _).symm ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (originalCobleDVRSecondEulerGammaToK_is_original_binary_coefficient K (v K)))
    ((Category.comp_id _).trans (Category.id_comp _).symm)

def originalCobleDVRSecondTranslatedActualEulerBinaryProductIso :
    W K ≅ pullback (standardBinaryProjection K) (standardBinaryProjection K) :=
  (originalCobleDVRSecondTranslatedActualEulerBinaryProduct_cartesian K A Q hm).isoPullback

theorem originalCobleDVRSecondTranslatedActualEulerBinaryProductIso_y :
    (originalCobleDVRSecondTranslatedActualEulerBinaryProductIso K A Q hm).hom≫pullback.fst
      (standardBinaryProjection K) (standardBinaryProjection K) =
        originalCobleDVRSecondTranslatedActualEulerBaseProjection K :=
  (originalCobleDVRSecondTranslatedActualEulerBinaryProduct_cartesian K A Q hm).isoPullback_hom_fst

theorem originalCobleDVRSecondTranslatedActualEulerBinaryProductIso_z :
    (originalCobleDVRSecondTranslatedActualEulerBinaryProductIso K A Q hm).hom≫pullback.snd
      (standardBinaryProjection K) (standardBinaryProjection K) = pz K A Q hm :=
  (originalCobleDVRSecondTranslatedActualEulerBinaryProduct_cartesian K A Q hm).isoPullback_hom_snd

theorem originalCobleDVRSecondTranslatedActualEulerProjection_GammaA_seam_square :
    originalCobleGammaConormalAChart K≫s K≫pz K A Q hm =
      Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap K (SrcA K)) ((aChartT K+1)^2)))≫
        standardBinaryPolynomialChartArrow K 0 := by
  obtain ⟨e,_,he⟩ := originalCobleDVRActualGammaATranslatedFrameUnitSection_original_coefficient_iso K A
  have hp := original_Coble_DVR_actual_translated_GammaA_local_Euler_compatibility K A Q (pz K A Q hm)
    (originalCobleDVRActualTranslatedEulerProjection_local K A Q hm (Sum.inl ()))
  exact originalCobleDVRActualGammaATranslatedSeamEulerGraph_of_local_ruling K A Q e he (pz K A Q hm) hp

end EPIPaperISexticProj.E0AlgebraicSpecialization
