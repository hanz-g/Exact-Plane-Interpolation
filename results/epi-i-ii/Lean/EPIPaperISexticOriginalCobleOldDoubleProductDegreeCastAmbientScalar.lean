import EPIPaperISexticOriginalCobleOldDegreeCastFrame

/-! Independent actual integer degree transport of the included
old product coefficient. No sextic residual, α, chosen eF or
dependent positive-degree frame in this declaration. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualNativeRegularProductPullback EPI.ActualNativeDoubleProductImage
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev S := OriginalCobleGluedOldArm K
private abbrev p := originalCobleGluedOldProjection K
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev D := originalCobleStrictTransformIdeal K
private abbrev M (n : ℤ) := originalCobleOldNativePulledTwistInt K n
private abbrev B (q : ℕ) (n : ℤ) := product ((D K)^q) (product ((J K)^(2*q)) (M K n))

theorem original_coble_old_double_product_degree_cast_ambient_scalar
    (q : ℕ) (n n' : ℤ) (hn : n=n') (V : (S K).Opens)
    (hV : V≤p K⁻¹ᵁ originalCobleSexticPowerFrameOpen K 0)
    (c : Γ(S K,V)) (s : Γ(B K q n,V))
    (hs : (doubleProductι ((J K)^(2*q)) ((D K)^q) (M K n)).app V s =
      c • ambientCompatibleFrameSection (M K n) V (originalCobleOldIntegerPlanePhysicalFrame K n 0 V hV)) :
    (doubleProductι ((J K)^(2*q)) ((D K)^q) (M K n')).app V
      ((originalCobleOldActualDoubleProductDegreeCast K q n n' hn).hom.app V s) =
      c • ambientCompatibleFrameSection (M K n') V (originalCobleOldIntegerPlanePhysicalFrame K n' 0 V hV) := by
  subst n'
  exact hs
end EPIPaperISexticProj.E0AlgebraicSpecialization
