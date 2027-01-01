import EPIPaperISexticOriginalCobleDVRSecondExtendingTargetOldProducts
import EPIActualNativeDoubleProductImage

/-! Retain the same-inclusion maps in both native old product
pullbacks, not merely Nonempty of the comparison. This fixes the
one global e_B choice for literal physical branch normalization. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.Modules Scheme.IdealSheafData
open EPI.ActualNativeRegularProductPullback EPI.ActualNativeRegularIdealPullback
open EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame EPI.ActualNativeDoubleProductImage
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev Old := OriginalCobleGluedOldArm K
private abbrev j := originalCobleDVROldToFirst K v
private abbrev z := originalCobleDVRSecondCentralToGlobal K v
private abbrev x := originalCobleDVRSecondCentralOldInclusion K v
private abbrev j₂ := x K v ≫ z K v
private abbrev Q := originalCobleDVRFirstMarkedExceptionalIdeal K v
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev D := originalCobleStrictTransformIdeal K
private abbrev W := (originalCobleDVRSecondGlobalExceptionalInclusion K v).ker

abbrev originalCobleOldActualInnerProduct (d q : ℕ) : (Old K).Modules :=
  product ((J K)^(2*q)) (originalCobleOldActualPulledTwist K d)

def originalCobleOldActualAmbientProductIso (d q : ℕ)
    (eJ : (pullback (j K v)).obj (originalCobleDVRFirstMarkedPlaneTwist K v d (2*q)) ≅
      originalCobleOldActualInnerProduct K d q) :
    (pullback (j₂ K v)).obj (originalCobleDVRSecondExtendingAmbient K v d q) ≅
      originalCobleOldActualInnerProduct K d q :=
  originalCobleDVRSecondExtendingAmbient_old_pullbackComp K v (x K v)
    (originalCobleDVRSecondCentralOldInclusion_over_old K v) d q ≪≫ eJ

structure OriginalCobleExtendingTargetOldInsertionData (d q : ℕ) where
  firstIso : (pullback (j K v)).obj (originalCobleDVRFirstMarkedPlaneTwist K v d (2*q)) ≅
    originalCobleOldActualInnerProduct K d q
  first_same_insertion :
    firstIso.hom ≫ productι ((J K)^(2*q)) (originalCobleOldActualPulledTwist K d) =
      (pullback (j K v)).map (productι ((Q K v)^(2*q)) (originalCobleDVRFirstPulledPlaneTwist K v d)) ≫
        (originalCobleDVRFirstPulledPlaneTwist_old_actual_iso K v d).hom
  outerIso : (pullback (j₂ K v)).obj (originalCobleDVRSecondExtendingTarget K v d q) ≅
    originalCobleOldActualExtendingProduct K d q
  outer_same_insertion :
    outerIso.hom ≫ productι ((D K)^q) (originalCobleOldActualInnerProduct K d q) =
      (pullback (j₂ K v)).map (originalCobleDVRSecondExtendingTargetInclusion K v d q) ≫
        (originalCobleOldActualAmbientProductIso K v d q firstIso).hom

theorem exists_original_coble_extending_target_old_insertion_data (d q : ℕ) :
    Nonempty (OriginalCobleExtendingTargetOldInsertionData K v d q) := by
  obtain ⟨eJ,heJ⟩ := originalCobleDVRFirstMarkedPlaneTwist_old_actual_product_iso K v d (2*q)
  let A := originalCobleDVRSecondExtendingAmbient K v d q
  let N := originalCobleOldActualInnerProduct K d q
  let k := originalCobleOldActualAmbientProductIso K v d q eJ
  have hW : ((W K v)^q).comap (j₂ K v) = (D K)^q :=
    (comap_pow (W K v) (j₂ K v) q).trans
      (congrArg (fun H : (Old K).IdealSheafData => H^q)
        (originalCobleDVRSecondGlobalW_ambient_ideal_cuts_to_old_Gamma K v (x K v)
          (originalCobleDVRSecondCentralOldInclusion_over_old K v)))
  have hA : HasNativeCofinalFrames A :=
    pullback_hasNativeCofinalFrames (originalCobleDVRSecondGlobalProjection K v) _
      (originalCobleDVRFirstMarkedPlaneTwist_hasNativeCofinalFrames K v d (2*q))
  obtain ⟨eW,heW⟩ := exists_native_pullback_regular_product_iso_of_atlases (j₂ K v)
    ((W K v)^q) ((D K)^q) hW
    (originalCobleDVRSecondGlobalExceptionalPower_regularPrincipal_everywhere K v q)
    (originalCobleOldGamma_power_atlas K q) A N hA k
  exact ⟨⟨eJ,heJ,eW,heW⟩⟩

theorem original_coble_actual_old_target_double_insertion (d q : ℕ)
    (A : OriginalCobleExtendingTargetOldInsertionData K v d q) :
    A.outerIso.hom ≫ doubleProductι ((J K)^(2*q)) ((D K)^q) (originalCobleOldActualPulledTwist K d) =
      (pullback (j₂ K v)).map (originalCobleDVRSecondExtendingTargetInclusion K v d q) ≫
        (originalCobleDVRSecondExtendingAmbient_old_pullbackComp K v (x K v)
          (originalCobleDVRSecondCentralOldInclusion_over_old K v) d q).hom ≫
        (pullback (j K v)).map (productι ((Q K v)^(2*q)) (originalCobleDVRFirstPulledPlaneTwist K v d)) ≫
          (originalCobleDVRFirstPulledPlaneTwist_old_actual_iso K v d).hom := by
  change A.outerIso.hom ≫ (productι ((D K)^q) (originalCobleOldActualInnerProduct K d q) ≫
    productι ((J K)^(2*q)) (originalCobleOldActualPulledTwist K d)) = _
  rw [← Category.assoc,A.outer_same_insertion,Category.assoc]
  change (pullback (j₂ K v)).map (originalCobleDVRSecondExtendingTargetInclusion K v d q) ≫
    ((originalCobleDVRSecondExtendingAmbient_old_pullbackComp K v (x K v)
        (originalCobleDVRSecondCentralOldInclusion_over_old K v) d q).hom ≫ A.firstIso.hom) ≫
      productι ((J K)^(2*q)) (originalCobleOldActualPulledTwist K d) = _
  rw [Category.assoc,A.first_same_insertion]

end EPIPaperISexticProj.E0AlgebraicSpecialization
