import EPIPaperISexticOriginalCobleOldDoubleProductSexticIso
import EPIPaperISexticOriginalCobleOldExtendingTargetInsertionData
import EPIPaperISexticOriginalCobleDVRSecondEiPhysicalSourceRadius
import EPIPaperISexticOriginalCobleWholeOldEiPlaneTwistCanonicalFrame

/-! Fix the actual source and extending-target trivializations on
one original E_i, retaining the same-inclusion maps on the total/old
schemes and the SAME plane coordinate frame. These choices are global
on the whole E_i, independently of its two ordered contacts. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeDoubleProductImage EPI.ActualNativeRegularProductPullback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev S := OriginalCobleGluedOldArm K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p₀ := originalCobleGluedOldProjection K
private abbrev p (i : Fin 10) := Limits.pullback.fst (p₀ K) (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K (v K) i
private abbrev π := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev J₁ := originalCobleDVRFirstMarkedExceptionalIdeal K (v K)
private abbrev J₂ := originalCobleDVRSecondPulledFirstExceptionalIdeal K (v K)
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev D := originalCobleStrictTransformIdeal K
private abbrev M (n : ℤ) := originalCobleOldNativePulledTwistInt K n
private abbrev B₀ (q : ℕ) (n : ℤ) := product ((D K)^q) (product ((J K)^(2*q)) (M K n))
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
private abbrev U := (p₀ K)⁻¹ᵁ originalCobleSexticPowerFrameOpen K 0
private abbrev d₀ (d : ℕ) := d%6
private abbrev q (d : ℕ) := d/6

structure OriginalCobleEiPhysicalExtendingCalibrationData (i : Fin 10) (d t : ℕ) where
  sourceIso : A K t ≅ ((J₂ K)^t).sheaf
  source_inclusion : sourceIso.hom≫((J₂ K)^t).sheafι=nativePulledIncludedIdeal (π K) ((J₁ K)^t)
  targetOld : OriginalCobleExtendingTargetOldInsertionData K (v K) d (q d)
  sexticIso : B₀ K (q d) ((d₀ d : ℤ)+((6*q d : ℕ):ℤ)) ≅ M K (d₀ d : ℤ)
  sextic_inclusion : sexticIso.hom≫originalCobleOldNativePulledSexticPower K (q d) (d₀ d) =
    doubleProductι ((J K)^(2*q d)) ((D K)^(q d)) (M K ((d₀ d : ℤ)+((6*q d : ℕ):ℤ)))
  planeFactor : E K i ⟶ (U K).toScheme
  plane_over : planeFactor≫(U K).ι=p K i

theorem exists_original_coble_Ei_physical_extending_calibration_data
    (i : Fin 10) (d t : ℕ) : Nonempty (OriginalCobleEiPhysicalExtendingCalibrationData K i d t) := by
  obtain ⟨eS,heS⟩ := original_coble_actual_second_pulled_first_exceptional_power_native_module K (v K) t
  obtain ⟨eOld⟩ := exists_original_coble_extending_target_old_insertion_data K (v K) d (q d)
  obtain ⟨eF,heF⟩ := originalCobleOldDoubleProduct_iso_via_actual_sextic_power K (q d) (d₀ d)
  obtain ⟨a,ha,_,_⟩ := original_coble_whole_old_Ei_plane_twist_same_original_A_frame K i (d₀ d : ℤ)
  exact ⟨⟨eS,heS,eOld,eF,heF,a,ha⟩⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
