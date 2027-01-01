import EPIActualNativeRegularProductPullbackAtlases
import EPIPaperISexticOriginalCobleDVRPlaneTwistingCutPositiveIso
import EPIPaperISexticOriginalCobleDVRSecondNativeExtendingTargetFrames
import EPIPaperISexticOriginalCobleDVRSecondExtendingOldIdealPowers
import EPIPaperISexticOriginalCobleDVRSecondOriginalCentralUnionAndSeam

/-! Original eB before the final sextic-power insertion: both genuine
J and W ideal-times modules cut to the labelled old powers, keeping
the exact native module and map on the same old closed component. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.IdealSheafData
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport EPI.ActualNativeRegularIdealPullback
open EPI.ActualNativeRegularProductPullback
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev Old := OriginalCobleGluedOldArm K
private abbrev p := originalCobleDVRFirstProjection K v
private abbrev p₀ := originalCobleGluedOldProjection K
private abbrev j := originalCobleDVROldToFirst K v
private abbrev z := originalCobleDVRSecondCentralToGlobal K v
private abbrev x := originalCobleDVRSecondCentralOldInclusion K v
private abbrev j₂ := x K v ≫ z K v
private abbrev J := originalCobleDVRFirstMarkedExceptionalIdeal K v
private abbrev J₀ := originalCobleOldExceptionalIdeal K
private abbrev D := originalCobleStrictTransformIdeal K
private abbrev W := (originalCobleDVRSecondGlobalExceptionalInclusion K v).ker

abbrev originalCobleOldActualPulledTwist (n : ℕ) : (Old K).Modules :=
  (pullback (p₀ K)).obj (Proj.twistingSheaf (planeGrade K) (n : ℤ))

def originalCobleDVRFirstPulledPlaneTwist_old_actual_iso (n : ℕ) :
    (pullback (j K v)).obj (originalCobleDVRFirstPulledPlaneTwist K v n) ≅
      originalCobleOldActualPulledTwist K n := by
  let σ := originalCobleDVRPlaneCut K
  let M := Proj.twistingSheaf (originalCobleDVRPlaneGrading K) (n : ℤ)
  exact (pullbackComp (j K v) (p K v)).app M ≪≫
    (pullbackCongr (originalCobleDVROldToFirst_over_plane K v)).app M ≪≫
    ((pullbackComp (p₀ K) σ).app M).symm ≪≫
    (pullback (p₀ K)).mapIso (originalCobleDVRPlaneTwistingCut_positive_iso K n)

private theorem originalOldJ_power_atlas (m : ℕ) :
    RegularPrincipalAroundEveryPoint ((J₀ K)^m) := by
  intro y
  obtain ⟨V,hy,b,hB⟩ := originalCobleOldExceptionalPowers_regular_principal_on_ambient K y
  have hReg : IsRegular (b^m) :=
    (Commute.isRegular_iff (fun s => mul_comm (b^m) s)).mpr (hB m).1
  exact ⟨V,hy,b^m,hReg,(hB m).2⟩

theorem originalCobleOldGamma_power_atlas (q : ℕ) :
    RegularPrincipalAroundEveryPoint ((D K)^q) := by
  intro y
  obtain ⟨V,hy,g,hg,hD⟩ := originalCobleOldStrictTransform_regular_principal_everywhere K y
  have hP : ((D K)^q).ideal V = Ideal.span (Set.singleton (g^q)) := by
    change ((D K).ideal V)^q = _
    rw [hD]
    exact Ideal.span_singleton_pow g q
  exact ⟨V,hy,g^q,IsRegular.pow q hg,hP⟩

theorem originalCobleDVRFirstMarkedPlaneTwist_old_actual_product_iso (n m : ℕ) :
    ∃ e : (pullback (j K v)).obj (originalCobleDVRFirstMarkedPlaneTwist K v n m) ≅
        product ((J₀ K)^m) (originalCobleOldActualPulledTwist K n),
      e.hom ≫ productι ((J₀ K)^m) (originalCobleOldActualPulledTwist K n) =
        (pullback (j K v)).map (productι ((J K v)^m) (originalCobleDVRFirstPulledPlaneTwist K v n)) ≫
          (originalCobleDVRFirstPulledPlaneTwist_old_actual_iso K v n).hom := by
  have hJ : ((J K v)^m).comap (j K v) = (J₀ K)^m :=
    (comap_pow (J K v) (j K v) m).trans
      (congrArg (fun H : (Old K).IdealSheafData => H^m)
        (originalCobleDVRFirstMarkedExceptionalIdeal_specializes K v))
  have hM : HasNativeCofinalFrames (originalCobleDVRFirstPulledPlaneTwist K v n) :=
    pullback_hasNativeCofinalFrames (p K v) _
      (originalCobleDVRPlaneTwist_hasNativeCofinalFrames K (n : ℤ))
  exact exists_native_pullback_regular_product_iso_of_atlases (j K v)
    ((J K v)^m) ((J₀ K)^m) hJ
    (originalCobleDVRFirstMarkedExceptionalPower_regularPrincipal_everywhere K v m)
    (originalOldJ_power_atlas K m) _ _ hM
    (originalCobleDVRFirstPulledPlaneTwist_old_actual_iso K v n)

abbrev originalCobleOldActualExtendingProduct (d q : ℕ) : (Old K).Modules :=
  product ((D K)^q) (product ((J₀ K)^(2*q)) (originalCobleOldActualPulledTwist K d))

theorem originalCobleDVRSecondExtendingTarget_old_actual_two_ideal_times (d q : ℕ) :
    Nonempty ((pullback (x K v)).obj
      ((pullback (z K v)).obj (originalCobleDVRSecondExtendingTarget K v d q)) ≅
        originalCobleOldActualExtendingProduct K d q) := by
  let A := originalCobleDVRSecondExtendingAmbient K v d q
  let M := originalCobleDVRSecondExtendingTarget K v d q
  let N := product ((J₀ K)^(2*q)) (originalCobleOldActualPulledTwist K d)
  obtain ⟨eJ,_⟩ := originalCobleDVRFirstMarkedPlaneTwist_old_actual_product_iso K v d (2*q)
  let k : (pullback (j₂ K v)).obj A ≅ N :=
    originalCobleDVRSecondExtendingAmbient_old_pullbackComp K v (x K v)
      (originalCobleDVRSecondCentralOldInclusion_over_old K v) d q ≪≫ eJ
  have hW : ((W K v)^q).comap (j₂ K v) = (D K)^q :=
    (comap_pow (W K v) (j₂ K v) q).trans
      (congrArg (fun H : (Old K).IdealSheafData => H^q)
        (originalCobleDVRSecondGlobalW_ambient_ideal_cuts_to_old_Gamma K v (x K v)
          (originalCobleDVRSecondCentralOldInclusion_over_old K v)))
  have hA : HasNativeCofinalFrames A :=
    pullback_hasNativeCofinalFrames (originalCobleDVRSecondGlobalProjection K v) _
      (originalCobleDVRFirstMarkedPlaneTwist_hasNativeCofinalFrames K v d (2*q))
  obtain ⟨eW,_⟩ := exists_native_pullback_regular_product_iso_of_atlases (j₂ K v)
    ((W K v)^q) ((D K)^q) hW
    (originalCobleDVRSecondGlobalExceptionalPower_regularPrincipal_everywhere K v q)
    (originalCobleOldGamma_power_atlas K q) A N hA k
  exact ⟨(pullbackComp (x K v) (z K v)).app M ≪≫ eW⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
