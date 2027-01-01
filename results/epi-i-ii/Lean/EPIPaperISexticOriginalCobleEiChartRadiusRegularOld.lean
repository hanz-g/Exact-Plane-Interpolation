import EPIPaperISexticOriginalCobleDVRSecondActualEiWeightedChart
import EPIPaperISexticOriginalCobleDVRSecondPulledFirstExceptionalRegularAtlas

/-! Every actual weighted chart has its true radius a regular
generator both on the original total scheme and on the literal old
affine preimage. The geometric regularity and native comap refer to
the same labelled family, not auxiliary generators. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.IdealSheafData
open EPI.ActualRegularPrincipalClosedAffine EPI.ActualRegularPrincipalPullback
open EPI.ActualNativeRegularIdealPullback EPI.ActualClosedFlagWeightedPair
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev Old := OriginalCobleGluedOldArm K
private abbrev j := originalCobleDVRSecondActualOldAmbientInclusion K v
private abbrev J₂ := originalCobleDVRSecondPulledFirstExceptionalIdeal K v
private abbrev J := originalCobleOldExceptionalIdeal K

theorem original_coble_actual_Ei_chart_radius_generates_regularly_on_old
    (i : Fin 10) (r : OriginalCobleActualEiWeightedChart K v i) :
    IsRegular r.radius ∧
      ∃ hAff : IsAffineOpen ((j K v) ⁻¹ᵁ r.A.val),
        IsRegular ((j K v).app r.A.val r.radius) ∧
        (J K).ideal (⟨(j K v) ⁻¹ᵁ r.A.val,hAff⟩ : (Old K).affineOpens) =
          Ideal.span (Set.singleton ((j K v).app r.A.val r.radius)) := by
  let _ : IsClosedImmersion (originalCobleDVRSecondCentralOldInclusion K v) :=
    originalCobleDVRSecondCentralOldInclusion_isClosedImmersion K v
  let _ : IsClosedImmersion (originalCobleDVRSecondCentralToGlobal K v) :=
    MorphismProperty.of_isPullback (originalCobleDVRSecondCentralOverOld_cartesian K v).flip
      (originalCobleDVROldToFirst_isClosedImmersion K v)
  let _ : IsClosedImmersion (j K v) := IsClosedImmersion.comp _ _
  let V := actual_closed_affine_preimage (j K v) r.A
  let u : Γ(Old K,V.val) := (j K v).app r.A.val r.radius
  have hR : IsRegular r.radius :=
    affine_generator_regular_of_regular_principal_atlas (J₂ K v)
      (original_coble_actual_second_pulled_first_exceptional_regular_principal K v) r.A r.radius r.radius_ideal
  have hJ : (J₂ K v).comap (j K v) = J K :=
    original_coble_actual_second_pulled_first_exceptional_on_old K v
  have hApp : (j K v).appLE r.A.val V.val le_rfl r.radius = u :=
    ConcreteCategory.congr_hom ((j K v).app_eq_appLE (U := r.A.val)).symm r.radius
  have hV : (J K).ideal V = Ideal.span (Set.singleton u) :=
    (congrArg (fun I : (Old K).IdealSheafData => I.ideal V) hJ).symm.trans
      ((actual_principal_ideal_comap_on_smaller_affine (j K v) (J₂ K v) r.A V le_rfl r.radius r.radius_ideal).trans
        (congrArg (fun z => Ideal.span (Set.singleton z)) hApp))
  have hOld : RegularPrincipalAroundEveryPoint (J K) := by
    intro y
    obtain ⟨A,hy,b,hb⟩ := originalCobleOldExceptionalPowers_regular_principal_on_ambient K y
    obtain ⟨hr,hs⟩ := hb 1
    exact ⟨A,hy,b^1,(Commute.isRegular_iff (fun z => mul_comm (b^1) z)).mpr hr,by simpa only [pow_one] using hs⟩
  exact ⟨hR,V.property,affine_generator_regular_of_regular_principal_atlas (J K) hOld V u hV,hV⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
