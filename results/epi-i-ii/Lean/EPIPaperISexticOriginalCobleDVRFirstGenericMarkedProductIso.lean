import EPIPaperISexticOriginalCobleDVRFirstGenericExceptionalRegularAtlas
import EPIPaperISexticOriginalCobleDVRGenericPlanePositiveTwistIso
import EPIPaperISexticOriginalCobleDVRSecondNativeExtendingTargetFrames
import EPIActualNativeRegularProductPullbackAtlases

/-! The original first marked product actually pulled to its true
marked generic blowup equals the literal generic ideal-power times
pullback of O(d) on the same original projective plane over Frac(K[[τ]]).
The exact included maps are retained, for later direct-image evaluation. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeRegularProductPullback EPI.ActualNativeRegularIdealPullback
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRFirstGenericBlowup K v
private abbrev j := originalCobleDVRFirstGenericBlowupToFirst K v
private abbrev g := originalCobleDVRFirstGenericBlowupToPlane K v
private abbrev p := originalCobleDVRGenericPlaneToDVR K
private abbrev π := originalCobleDVRFirstProjection K v
private abbrev J := originalCobleDVRFirstMarkedExceptionalIdeal K v
private abbrev D := originalCobleDVRFirstGenericExceptionalIdeal K v
private abbrev F := MvPolynomial.homogeneousSubmodule (Fin 3) (FractionRing (PowerSeries K))

def originalCobleDVRFirstGenericPulledPlaneTwist (d : ℕ) : (Y K v).Modules :=
  (pullback (g K v)).obj (Proj.twistingSheaf (F K) (d : ℤ))

def originalCobleDVRFirstPulledPlaneTwist_generic_actual_iso (d : ℕ) :
    (pullback (j K v)).obj (originalCobleDVRFirstPulledPlaneTwist K v d) ≅
      originalCobleDVRFirstGenericPulledPlaneTwist K v d := by
  let M := Proj.twistingSheaf (originalCobleDVRPlaneGrading K) (d : ℤ)
  have h : j K v≫π K v = g K v≫p K := Limits.pullback.condition
  exact (pullbackComp (j K v) (π K v)).app M ≪≫
    (pullbackCongr h).app M ≪≫ ((pullbackComp (g K v) (p K)).app M).symm ≪≫
      (pullback (g K v)).mapIso (originalCobleDVRGenericPlanePositiveTwistIso K d)

abbrev originalCobleDVRFirstGenericMarkedPlaneTwist (d m : ℕ) : (Y K v).Modules :=
  product ((D K v)^m) (originalCobleDVRFirstGenericPulledPlaneTwist K v d)

theorem original_coble_actual_first_generic_marked_product_same_insertion (d m : ℕ) :
    ∃ e : (pullback (j K v)).obj (originalCobleDVRFirstMarkedPlaneTwist K v d m) ≅
        originalCobleDVRFirstGenericMarkedPlaneTwist K v d m,
      e.hom ≫ productι ((D K v)^m) (originalCobleDVRFirstGenericPulledPlaneTwist K v d) =
        (pullback (j K v)).map (productι ((J K v)^m) (originalCobleDVRFirstPulledPlaneTwist K v d)) ≫
          (originalCobleDVRFirstPulledPlaneTwist_generic_actual_iso K v d).hom := by
  let M := originalCobleDVRFirstPulledPlaneTwist K v d
  let N := originalCobleDVRFirstGenericPulledPlaneTwist K v d
  have hM : HasNativeCofinalFrames M :=
    pullback_hasNativeCofinalFrames (π K v) _
      (originalCobleDVRPlaneTwist_hasNativeCofinalFrames K (d : ℤ))
  exact exists_native_pullback_regular_product_iso_of_atlases (j K v)
    ((J K v)^m) ((D K v)^m) (original_Coble_actual_generic_exceptional_power_comap K v m)
    (originalCobleDVRFirstMarkedExceptionalPower_regularPrincipal_everywhere K v m)
    (original_Coble_actual_generic_exceptional_power_regular_principal K v m)
    M N hM (originalCobleDVRFirstPulledPlaneTwist_generic_actual_iso K v d)

end EPIPaperISexticProj.E0AlgebraicSpecialization
