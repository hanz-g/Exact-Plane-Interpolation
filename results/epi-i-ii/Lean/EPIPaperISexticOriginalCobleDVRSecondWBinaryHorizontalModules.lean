import EPIPaperISexticOriginalCobleDVRSecondWGammaHorizontalPullbackFrame
import EPIPaperISexticOriginalCobleGammaBinaryNativeOldPowersActualAtlas

/-! Actual normalized horizontal frames on the original W. Only the
ambient target before the final W ideal multiplication is identified
here, using the original same-inclusion marked product. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace AlgebraicGeometry.Scheme.Modules
open EPI.ActualHorizontalPullbackFrame EPI.ActualNativeRegularProductPullback
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev G := originalCobleDVRSecondGlobalWToGamma K v
private abbrev E := originalCobleStrictTransformIsoSource K
private abbrev a := originalCobleActualStrictTransformInclusion K
private abbrev f := (E K).inv ≫ a K
private abbrev i := originalCobleDVRSecondCentralToGlobal K v
private abbrev w := originalCobleDVRSecondGlobalWToCentral K v
private abbrev Jb := originalCobleGammaBinaryOldIdeal K
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev AW (t : ℕ) := (pullback (w K v)).obj
  ((pullback (i K v)).obj (originalCobleDVRSecondExtendingSource K v t))
private abbrev BW₀ (d q : ℕ) := (pullback (w K v)).obj
  ((pullback (i K v)).obj (originalCobleDVRSecondExtendingAmbient K v d q))

abbrev originalCobleDVRSecondWToBinaryGamma := G K v ≫ (E K).hom

private theorem to_binary_Gamma_over_old :
    originalCobleDVRSecondWToBinaryGamma K v ≫ f K = G K v ≫ a K := by
  let e := E K
  change (G K v ≫ e.hom) ≫ (e.inv ≫ a K) = _
  rw [Category.assoc, ← Category.assoc e.hom e.inv, e.hom_inv_id, Category.id_comp]

def originalCobleDVRSecondW_pullback_old_via_binary_Gamma (M : (OriginalCobleGluedOldArm K).Modules) :
    (pullback (G K v)).obj ((pullback (a K)).obj M) ≅
      (pullback (originalCobleDVRSecondWToBinaryGamma K v)).obj ((pullback (f K)).obj M) :=
  (pullbackComp (G K v) (a K)).app M ≪≫
    (pullbackCongr (to_binary_Gamma_over_old K v).symm).app M ≪≫
      ((pullbackComp (originalCobleDVRSecondWToBinaryGamma K v) (f K)).app M).symm

def originalCobleDVRSecondWNativeSourceBinaryIso (t : ℕ) :
    AW K v t ≅ (pullback (originalCobleDVRSecondWToBinaryGamma K v)).obj ((Jb K)^t).sheaf :=
  let e := Classical.choose (originalCobleGammaBinaryNativeOldJPowerIso_actual_atlas K t)
  originalCobleDVRSecondWSourceIso_from_Gamma K v t ≪≫
    originalCobleDVRSecondW_pullback_old_via_binary_Gamma K v ((J K)^t).sheaf ≪≫
      (pullback (originalCobleDVRSecondWToBinaryGamma K v)).mapIso e

def originalCobleDVRSecondWNativeAmbientBinaryIso (d q : ℕ) :
    BW₀ K v d q ≅ (pullback (originalCobleDVRSecondWToBinaryGamma K v)).obj
      (product ((Jb K)^(2*q)) (gammaBinaryTwist K d)) :=
  let e := Classical.choose (originalCobleGammaBinaryNativeOldTwistProductIso_actual_atlas K d (2*q))
  originalCobleDVRSecondWAmbientIso_from_Gamma K v d q ≪≫
    originalCobleDVRSecondW_pullback_old_via_binary_Gamma K v
      (product ((J K)^(2*q)) (originalCobleOldActualPulledTwist K d)) ≪≫
        (pullback (originalCobleDVRSecondWToBinaryGamma K v)).mapIso e

abbrev originalCobleDVRSecondWNativeSourceFrame_from_binary_Gamma (t : ℕ)
    (U : (Proj (grade K)).Opens) (e : O U.toScheme ≅ ((Jb K)^t).sheaf.restrict U.ι) :
    let V := originalCobleDVRSecondWToBinaryGamma K v ⁻¹ᵁ U
    O V.toScheme ≅ (AW K v t).restrict V.ι :=
  comparedPullbackFrame (originalCobleDVRSecondWToBinaryGamma K v) U _ _
    (originalCobleDVRSecondWNativeSourceBinaryIso K v t) e

abbrev originalCobleDVRSecondWNativeAmbientFrame_from_binary_Gamma (d q : ℕ)
    (U : (Proj (grade K)).Opens)
    (e : O U.toScheme ≅ (product ((Jb K)^(2*q)) (gammaBinaryTwist K d)).restrict U.ι) :
    let V := originalCobleDVRSecondWToBinaryGamma K v ⁻¹ᵁ U
    O V.toScheme ≅ (BW₀ K v d q).restrict V.ι :=
  comparedPullbackFrame (originalCobleDVRSecondWToBinaryGamma K v) U _ _
    (originalCobleDVRSecondWNativeAmbientBinaryIso K v d q) e

end EPIPaperISexticProj.E0AlgebraicSpecialization
