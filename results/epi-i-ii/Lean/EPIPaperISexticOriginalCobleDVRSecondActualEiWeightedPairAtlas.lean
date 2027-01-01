import EPIPaperISexticOriginalCobleDVRSecondFirstExceptionalOnOld
import EPIPaperISexticOriginalCobleWholeOldEiTotalOwnIdeal
import EPIPaperISexticOriginalCobleDVRFirstExceptionalPowerAtlas
import EPIPaperISexticOriginalCobleDVRSecondActualOldAmbientPrincipalAtlas
import EPIActualClosedFlagWeightedPair

/-! At every point of each original marked whole old E_i the actual
second total family admits cofinal affine (1,2)-weighted generators.
The weight-one equation generates the pulled first exceptional ideal,
the weight-two equation the true old component kernel, and reduction
gives the single original labelled E_i ideal. No alternative family
and no assumption on the geometry of the ruled W. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.IdealSheafData
open EPI.ActualNativeRegularIdealPullback EPI.ActualClosedFlagWeightedPair
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev S := OriginalCobleGluedOldArm K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev j := originalCobleDVRSecondActualOldAmbientInclusion K v
private abbrev J := originalCobleDVRSecondPulledFirstExceptionalIdeal K v

private instance actual_old_ambient_closed : IsClosedImmersion (j K v) := by
  let _ : IsClosedImmersion (originalCobleDVRSecondCentralOldInclusion K v) :=
    originalCobleDVRSecondCentralOldInclusion_isClosedImmersion K v
  let _ : IsClosedImmersion (originalCobleDVRSecondCentralToGlobal K v) :=
    MorphismProperty.of_isPullback (originalCobleDVRSecondCentralOverOld_cartesian K v).flip
      (originalCobleDVROldToFirst_isClosedImmersion K v)
  exact IsClosedImmersion.comp _ _

private instance actual_old_Ei_closed (i : Fin 10) : IsClosedImmersion (p K i) := by
  let _ : IsClosedImmersion (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i)) := by
    change IsClosedImmersion (originalY0MarkedFieldPoint K (originalCobleFinTenOrder i) ≫
      literalSexticOriginalQuotientToPlane K)
    let _ : IsClosedImmersion (originalY0MarkedFieldPoint K (originalCobleFinTenOrder i)) :=
      originalY0MarkedFieldPoint_isClosedImmersion K (originalCobleFinTenOrder i)
    let _ : IsClosedImmersion (literalSexticOriginalQuotientToPlane K) :=
      literalSexticOriginalQuotientToPlane_isClosedImmersion K
    infer_instance
  infer_instance

private theorem first_J_atlas :
    RegularPrincipalAroundEveryPoint (originalCobleDVRFirstMarkedExceptionalIdeal K v) := by
  intro x
  simpa only [pow_one] using originalCobleDVRFirstMarkedExceptionalPower_regularPrincipal_everywhere K v 1 x

private theorem old_J_atlas :
    RegularPrincipalAroundEveryPoint (originalCobleOldExceptionalIdeal K) := by
  intro x
  obtain ⟨W,hW,a,ha⟩ := originalCobleOldExceptionalPowers_regular_principal_on_ambient K x
  obtain ⟨hr,he⟩ := ha 1
  exact ⟨W,hW,a ^ 1,(Commute.isRegular_iff (fun r => mul_comm (a ^ 1) r)).mpr hr,
    by simpa only [pow_one] using he⟩

theorem original_coble_actual_Ei_cofinal_ambient_weighted_regular_pair
    (i : Fin 10) (T : (Y K v).Opens) (x : E K i) (hx : j K v (p K i x) ∈ T) :
    ∃ (A : (Y K v).affineOpens) (_ : A.val ≤ T), j K v (p K i x) ∈ A.val ∧
      ∃ u w : Γ(Y K v,A.val),
        (J K v).ideal A = Ideal.span (Set.singleton u) ∧
        (originalCobleDVRSecondActualOldAmbientIdeal K v).ideal A = Ideal.span (Set.singleton w) ∧
        IsRegular w ∧ IsLeftRegular (Ideal.Quotient.mk (Ideal.span (Set.singleton w)) u) ∧
        (originalCobleOldExceptionalIdeal K).ideal (actual_closed_affine_preimage (j K v) A) =
          (p K i).ker.ideal (actual_closed_affine_preimage (j K v) A) := by
  have hImage : (J K v).comap (j K v) = originalCobleOldExceptionalIdeal K :=
    original_coble_actual_second_pulled_first_exceptional_on_old K v
  have hU : PrincipalAffineAroundEveryPoint (J K v) :=
    principal_affine_atlas_comap_of_regular_principal (originalCobleDVRSecondGlobalProjection K v)
      (originalCobleDVRFirstMarkedExceptionalIdeal K v) (first_J_atlas K v)
  have hV : RegularPrincipalAroundEveryPoint (j K v).ker :=
    original_coble_actual_old_ambient_ideal_regular_principal_everywhere K v
  have hR : RegularPrincipalAroundEveryPoint ((J K v).comap (j K v)) := hImage.symm ▸ old_J_atlas K
  have hOwn (y : E K i) : ∃ B : (S K).affineOpens, p K i y ∈ B.val ∧
      ((J K v).comap (j K v)).ideal B = (p K i).ker.ideal B := by
    obtain ⟨B,hB,he⟩ := original_coble_whole_old_Ei_total_exceptional_equals_own_on_neighbourhood K i y
    exact ⟨B,hB,(congrArg (fun I : (S K).IdealSheafData => I.ideal B) hImage).trans he⟩
  obtain ⟨A,hAT,hA,u,w,hu,hw,hr,hru,hOwnA⟩ :=
    exists_actual_closed_flag_cofinal_weighted_pair (j K v) (p K i) (J K v) hV hU hR hOwn T x hx
  exact ⟨A,hAT,hA,u,w,hu,hw,hr,hru,
    (congrArg (fun I : (S K).IdealSheafData => I.ideal (actual_closed_affine_preimage (j K v) A)) hImage).symm.trans
      hOwnA⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
