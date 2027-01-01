import EPIPaperISexticOriginalCobleDVRSecondTranslatedGlobalSeamGraph
import EPIPaperISexticOriginalCobleDVRSecondActualWComponentNormalLine

/-! The new physical W and the original unshifted physical W are
different schemes over the first family. Their genuine product
coordinates give a fibre-preserving iso with base reflection, carrying
the literal new closed seam to the literal old closed seam.
Consequently the actual seam ideal module pulls back with the
same inclusion. No arbitrary choice of new graph ideal is made. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules Scheme.IdealSheafData
open EPIPaperI.CobleSecondBlowupChart EPI.ActualNativeRegularIdealPullback
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualTranslatedEulerCechArc K (1 : K)
private abbrev v₀ := originalCobleDVRActualEulerCechArc K
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev W₀ := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v₀ K)
private abbrev p := standardBinaryProjection K
private abbrev T := standardBinaryTranslatedBaseReflection K
private abbrev e := originalCobleStrictTransformIsoSource K
private abbrev s := originalCobleDVRSecondCentralGammaToW K (v K)
private abbrev s₀ := originalCobleDVRSecondCentralGammaToW K (v₀ K)
private abbrev q := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev q₀ := originalCobleDVRSecondGlobalWToGamma K (v₀ K)
private abbrev py := originalCobleDVRSecondTranslatedActualEulerBaseProjection K
private abbrev py₀ := originalCobleDVRSecondActualEulerBaseProjection K
private abbrev pz₀ := originalCobleDVRSecondActualEulerProjection K
private abbrev D := OriginalCobleDVRActualGammaATranslatedEulerFrameData K
variable (A : D K) (Q : OriginalCobleDVRActualGammaATranslatedReferenceOrderedData K A)
variable (hm : OriginalCobleDVRActualTranslatedEulerMixedReferenceAgreement K A Q)
private abbrev pz := originalCobleDVRActualTranslatedEulerProjection K A Q hm
private abbrev E₀ := originalCobleDVRSecondActualEulerBinaryProductIso K

theorem originalCobleDVRSecondTranslated_actual_reflected_product_cartesian :
    IsPullback (py K≫(T K).hom) (pz K A Q hm) (p K) (p K) :=
  (originalCobleDVRSecondTranslatedActualEulerBinaryProduct_cartesian K A Q hm).of_iso
    (Iso.refl _) (T K) (Iso.refl _) (Iso.refl _)
    (Category.id_comp _).symm ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (standardBinaryTranslatedBaseReflection_over K).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
private abbrev E := (originalCobleDVRSecondTranslated_actual_reflected_product_cartesian K A Q hm).isoPullback

def originalCobleDVRSecondTranslatedSeamIsoToOriginal : W K ≅ W₀ K :=
  E K A Q hm ≪≫ (E₀ K).symm

def originalCobleDVRSecondTranslatedSeamBaseIso :
    OriginalCobleActualStrictTransform K ≅ OriginalCobleActualStrictTransform K :=
  e K ≪≫ T K ≪≫ (e K).symm

private abbrev F := originalCobleDVRSecondTranslatedSeamIsoToOriginal K A Q hm
private abbrev γ := originalCobleDVRSecondTranslatedSeamBaseIso K

theorem originalCobleDVRSecondTranslatedSeamIsoToOriginal_y :
    (F K A Q hm).hom≫py₀ K=py K≫(T K).hom := by
  have hOld : (E₀ K).inv≫py₀ K=pullback.fst (p K) (p K) :=
    (congrArg ((E₀ K).inv≫·) (originalCobleDVRSecondActualEulerBinaryProductIso_y K)).symm.trans
      (Iso.inv_hom_id_assoc (E₀ K) _)
  exact (Category.assoc _ _ _).trans ((congrArg ((E K A Q hm).hom≫·) hOld).trans
    (originalCobleDVRSecondTranslated_actual_reflected_product_cartesian K A Q hm).isoPullback_hom_fst)

theorem originalCobleDVRSecondTranslatedSeamIsoToOriginal_z :
    (F K A Q hm).hom≫pz₀ K=pz K A Q hm := by
  have hOld : (E₀ K).inv≫pz₀ K=pullback.snd (p K) (p K) :=
    (congrArg ((E₀ K).inv≫·) (originalCobleDVRSecondActualEulerBinaryProductIso_z K)).symm.trans
      (Iso.inv_hom_id_assoc (E₀ K) _)
  exact (Category.assoc _ _ _).trans ((congrArg ((E K A Q hm).hom≫·) hOld).trans
    (originalCobleDVRSecondTranslated_actual_reflected_product_cartesian K A Q hm).isoPullback_hom_snd)

theorem originalCobleDVRSecondTranslatedSeamIsoToOriginal_seam :
    s K≫(F K A Q hm).hom=(γ K).hom≫s₀ K := by
  let _ : IsIso (originalCobleDVRSecondOldClosureToOriginal K (v K)) :=
    originalCobleDVRSecondOldClosureToOriginal_isIso K (v K)
  let _ : IsIso (originalCobleDVRSecondOldClosureToOriginal K (v₀ K)) :=
    originalCobleDVRSecondOldClosureToOriginal_isIso K (v₀ K)
  have hs : s K≫q K=𝟙 _ := originalCobleDVRSecondCanonicalOldSeam_over_originalGamma K (v K)
  have hs₀ : s₀ K≫q₀ K=𝟙 _ := originalCobleDVRSecondCanonicalOldSeam_over_originalGamma K (v₀ K)
  have hBase : (γ K).hom≫(e K).hom=(e K).hom≫(T K).hom := by
    change ((e K).hom≫(T K).hom≫(e K).inv)≫(e K).hom=_
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have hGraph := originalCobleDVRSecondTranslatedActualEulerSeamQuadraticMap_eq_reflection K A Q hm
  have hGraph' : s K≫pz K A Q hm=(γ K).hom≫s₀ K≫pz₀ K := by
    change (e K).inv≫s K≫pz K A Q hm=(T K).hom≫(e K).inv≫s₀ K≫pz₀ K at hGraph
    have hh := congrArg ((e K).hom≫·) hGraph
    change s K≫pz K A Q hm=((e K).hom≫(T K).hom≫(e K).inv)≫s₀ K≫pz₀ K
    simpa only [Category.assoc,Iso.hom_inv_id_assoc] using hh
  apply (cancel_mono (E₀ K).hom).mp
  apply pullback.hom_ext
  · simp only [Category.assoc,originalCobleDVRSecondActualEulerBinaryProductIso_y,
      originalCobleDVRSecondTranslatedSeamIsoToOriginal_y]
    change s K≫q K≫(e K).hom≫(T K).hom=(γ K).hom≫s₀ K≫q₀ K≫(e K).hom
    calc
      _ = (s K≫q K)≫(e K).hom≫(T K).hom := (Category.assoc _ _ _).symm
      _ = (e K).hom≫(T K).hom := (congrArg (·≫(e K).hom≫(T K).hom) hs).trans (Category.id_comp _)
      _ = (γ K).hom≫(e K).hom := hBase.symm
      _ = (γ K).hom≫(𝟙 _)≫(e K).hom := congrArg ((γ K).hom≫·) (Category.id_comp _).symm
      _ = (γ K).hom≫(s₀ K≫q₀ K)≫(e K).hom := congrArg (fun z => (γ K).hom≫z≫(e K).hom) hs₀.symm
      _ = _ := by simp only [Category.assoc]
  · simpa only [Category.assoc,originalCobleDVRSecondActualEulerBinaryProductIso_z,
      originalCobleDVRSecondTranslatedSeamIsoToOriginal_z] using hGraph'

theorem originalCobleDVRSecondTranslatedSeamIsoToOriginal_kernel :
    (s₀ K).ker.comap (F K A Q hm).hom=(s K).ker := by
  let _ : IsClosedImmersion (originalCobleDVRSecondCentralOldInclusion K (v₀ K)) :=
    originalCobleDVRSecondCentralOldInclusion_isClosedImmersion K (v₀ K)
  let _ : IsClosedImmersion (s₀ K) := MorphismProperty.of_isPullback
    (originalCobleDVRSecondCentralGammaSeam_cartesian K (v₀ K)) inferInstance
  have h : IsPullback (s K) (γ K).hom (F K A Q hm).hom (s₀ K) :=
    IsPullback.of_vert_isIso ⟨originalCobleDVRSecondTranslatedSeamIsoToOriginal_seam K A Q hm⟩
  have hK : (s K).ker=(s₀ K).ker.comap (F K A Q hm).hom := by
    rw [← h.isoPullback_hom_fst,Scheme.Hom.ker_comp_of_isIso,ker_fst_of_isClosedImmersion]
  exact hK.symm

theorem originalCobleDVRSecondTranslatedSeamIsoToOriginal_ideal_module :
    ∃ E : (Scheme.Modules.pullback (F K A Q hm).hom).obj (s₀ K).ker.sheaf ≅ (s K).ker.sheaf,
      E.hom≫(s K).ker.sheafι=nativePulledIncludedIdeal (F K A Q hm).hom (s₀ K).ker :=
  exists_native_pullback_regular_ideal_iso_of_atlases (F K A Q hm).hom (s₀ K).ker (s K).ker
    (originalCobleDVRSecondTranslatedSeamIsoToOriginal_kernel K A Q hm)
    (original_coble_actual_W_seam_ideal_regular_principal_everywhere K (v₀ K))
    (original_coble_actual_W_seam_ideal_regular_principal_everywhere K (v K))

end EPIPaperISexticProj.E0AlgebraicSpecialization
