import EPIPaperISexticOriginalCobleDVRSecondFirstExceptionalOnOld
import EPIPaperISexticOriginalCobleDVRSecondGlobalReesIntegral
import EPIPaperISexticOriginalCobleDVRFirstExceptionalPowerAtlas
import EPIPaperISexticOriginalCobleOldLeftOverlapIntegral
import EPIActualIntegralPrincipalAtlasRegular

/-! The true first exceptional ideal pulled into the entire original
second family has a regular-principal atlas. The proof uses actual
integrality and its nonzero regular image on the same old component,
not a flatness assertion for the second blow-up. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData
open EPI.ActualNativeRegularIdealPullback EPI.ActualClosedFlagWeightedPair
open EPI.ActualIntegralPrincipalAtlasRegular
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev S := OriginalCobleGluedOldArm K
private abbrev J := originalCobleDVRSecondPulledFirstExceptionalIdeal K v
private abbrev p := originalCobleDVRSecondGlobalProjection K v
private abbrev j := originalCobleDVRSecondCentralOldInclusion K v ≫ originalCobleDVRSecondCentralToGlobal K v
private abbrev Q := originalCobleDVRFirstMarkedExceptionalIdeal K v
private abbrev J₀ := originalCobleOldExceptionalIdeal K

theorem original_coble_actual_second_pulled_first_exceptional_regular_principal :
    RegularPrincipalAroundEveryPoint (J K v) := by
  let _ : IsIntegral (Y K v) := originalCobleDVRSecondGlobalRees_isIntegral K v
  have hFirst : RegularPrincipalAroundEveryPoint (Q K v) := by
    intro y
    simpa only [pow_one] using originalCobleDVRFirstMarkedExceptionalPower_regularPrincipal_everywhere K v 1 y
  have hOld : RegularPrincipalAroundEveryPoint (J₀ K) := by
    intro y
    obtain ⟨U,hU,a,ha⟩ := originalCobleOldExceptionalPowers_regular_principal_on_ambient K y
    obtain ⟨hr,hI⟩ := ha 1
    exact ⟨U,hU,a^1,(Commute.isRegular_iff (fun r => mul_comm (a^1) r)).mpr hr,
      by simpa only [pow_one] using hI⟩
  have hP : PrincipalAffineAroundEveryPoint (J K v) :=
    principal_affine_atlas_comap_of_regular_principal (p K v) (Q K v) hFirst
  have hImage : (J K v).comap (j K v) = J₀ K :=
    original_coble_actual_second_pulled_first_exceptional_on_old K v
  obtain ⟨z⟩ := originalCobleOldLeftOverlap_nonempty K
  let x : S K := originalCobleOldLeftEmbedding K z.val
  exact actual_integral_principal_atlas_regular_from_test_pullback (j K v) x (J K v) hP
    (hImage.symm ▸ hOld)

end EPIPaperISexticProj.E0AlgebraicSpecialization
