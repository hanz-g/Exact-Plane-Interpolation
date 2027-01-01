import EPIPaperISexticOriginalCobleGammaBinaryNativeOldPowersAndProduct
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev E := originalCobleStrictTransformIsoSource K
private abbrev a := originalCobleActualStrictTransformInclusion K
private abbrev f := (E K).inv ≫ a K
private abbrev p := originalCobleGluedOldProjection K
private abbrev ν := literalSexticOriginalToPlane K
private abbrev M (d : ℕ) := gammaTargetTwist K d
private abbrev N (d : ℕ) := gammaBinaryTwist K d
private abbrev H (d : ℕ) := (pullback (p K)).obj (M K d)

theorem original_Coble_actual_binary_old_to_plane : f K ≫ p K = ν K := by
  exact (Category.assoc (E K).inv (a K) (p K)).trans
    ((congrArg (fun g => (E K).inv ≫ g) (original_Coble_Gamma_old_plane_via_actual_binary_source K).symm).trans
      ((Category.assoc (E K).inv (E K).hom (ν K)).symm.trans
        ((congrArg (fun g => g ≫ ν K) (E K).inv_hom_id).trans (Category.id_comp _))))

theorem original_Coble_actual_binary_old_plane_twist_comparison (d : ℕ) :
    originalCobleGammaBinaryNativeOldPlaneTwistIso K d =
      (pullbackComp (f K) (p K)).app (M K d) ≪≫
        (pullbackCongr (original_Coble_actual_binary_old_to_plane K)).app (M K d) ≪≫
          originalGammaBinaryNativeTwistIso K d := by
  unfold originalCobleGammaBinaryNativeOldPlaneTwistIso
  rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
