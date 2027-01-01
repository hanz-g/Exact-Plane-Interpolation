import EPIPaperISexticOriginalCobleGammaBinaryNativeOldPowersAndProduct
import EPIPaperISexticOriginalCobleGammaOldJRegularAtlas

/-! Remove the remaining atlas hypothesis using the actual same-old
Gamma regular-principal atlas, with the exact named binary image ideal. -/
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeRegularProductPullback
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev f := (originalCobleStrictTransformIsoSource K).inv ≫ originalCobleActualStrictTransformInclusion K
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev D := originalCobleGammaBinaryOldIdeal K
private abbrev H (d : ℕ) := (pullback (originalCobleGluedOldProjection K)).obj (gammaTargetTwist K d)

theorem originalCobleGammaBinaryNativeOldJPowerIso_actual_atlas (m : ℕ) :
    ∃ e : (pullback (f K)).obj ((J K)^m).sheaf ≅ ((D K)^m).sheaf,
      e.hom ≫ ((D K)^m).sheafι = nativePulledIncludedIdeal (f K) ((J K)^m) :=
  originalCobleGammaBinaryNativeOldJPowerIso K
    (original_Coble_Gamma_old_image_ideal_regular_principal_at K) m

theorem originalCobleGammaBinaryNativeOldTwistProductIso_actual_atlas (d m : ℕ) :
    ∃ e : (pullback (f K)).obj (product ((J K)^m) (H K d)) ≅
        product ((D K)^m) (gammaBinaryTwist K d),
      e.hom ≫ productι ((D K)^m) (gammaBinaryTwist K d) =
        (pullback (f K)).map (productι ((J K)^m) (H K d)) ≫
          (originalCobleGammaBinaryNativeOldPlaneTwistIso K d).hom :=
  originalCobleGammaBinaryNativeOldTwistProductIso K
    (original_Coble_Gamma_old_image_ideal_regular_principal_at K) d m

end EPIPaperISexticProj.E0AlgebraicSpecialization
