import EPIPaperISexticOriginalCobleDVRSecondGlobalWIntegral
import EPIPaperISexticOriginalCobleDVRSecondNativeOneTwistLinearQuotient
import EPIActualNativeHomDenseRestriction
import EPIActualNativeHomRestrictLinear

/-! The exact native Hom used in §13.3 restricts K-linearly and
injectively to every nonempty native open of the actual original W.
The scalar action is the same actual W coefficient, restricted along
the literal chart inclusion. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport EPI.ActualNativeHomDenseRestriction
open EPI.ActualNativeHomScalar
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev i := originalCobleDVRSecondCentralToGlobal K v
private abbrev w := originalCobleDVRSecondGlobalWToCentral K v
private abbrev AW := pullback (i K v) ⋙ pullback (w K v)
private abbrev A₀ (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B₀ (d : ℕ) := originalCobleDVRSecondExtendingTarget K v d (d/6)
private abbrev A (t : ℕ) := (AW K v).obj (A₀ K v t)
private abbrev B (d : ℕ) := (AW K v).obj (B₀ K v d)
private abbrev k := originalActualGlobalFieldScalar K (originalCobleSecondWToK K v)

theorem originalCoble_actual_W_source_hasNativeCofinalFrames (t : ℕ) :
    HasNativeCofinalFrames (A K v t) :=
  pullback_hasNativeCofinalFrames (w K v) _
    (pullback_hasNativeCofinalFrames (i K v) _
      (originalCobleDVRSecondExtendingSource_hasNativeCofinalFrames K v t))

theorem originalCoble_actual_W_target_hasNativeCofinalFrames (d : ℕ) :
    HasNativeCofinalFrames (B K v d) :=
  pullback_hasNativeCofinalFrames (w K v) _
    (pullback_hasNativeCofinalFrames (i K v) _
      (originalCobleDVRSecondExtendingTarget_hasNativeCofinalFrames K v d (d/6)))

abbrev originalCobleActualWOpenNativeHomModule (d t : ℕ) (U : (W K v).Opens) :
    Module K ((A K v t).restrict U.ι ⟶ (B K v d).restrict U.ι) :=
  actualNativeHomModule (U.ι.appTop.hom.comp (k K v)) ((A K v t).restrict U.ι) ((B K v d).restrict U.ι)

def originalCobleActualWOpenNativeHomRestriction (d t : ℕ) (U : (W K v).Opens) :
    letI := originalCobleExtensionWHomModule K v d t
    letI := originalCobleActualWOpenNativeHomModule K v d t U
    (A K v t ⟶ B K v d) →ₗ[K] ((A K v t).restrict U.ι ⟶ (B K v d).restrict U.ι) :=
  actualNativeHomRestrictLinear U.ι (M := A K v t) (N := B K v d)
    (k K v) (U.ι.appTop.hom.comp (k K v)) rfl

theorem originalCobleActualWOpenNativeHomRestriction_apply (d t : ℕ) (U : (W K v).Opens)
    (a : A K v t ⟶ B K v d) :
    originalCobleActualWOpenNativeHomRestriction K v d t U a = (restrictFunctor U.ι).map a := rfl

theorem originalCobleActualWOpenNativeHomRestriction_injective (d t : ℕ) (U : (W K v).Opens)
    (hU : (U : Set (W K v)).Nonempty) :
    Function.Injective (originalCobleActualWOpenNativeHomRestriction K v d t U) := by
  let _ : IsIntegral (W K v) := originalCobleDVRSecondGlobalW_isIntegral K v
  exact actual_native_Hom_restriction_injective (A K v t) (B K v d)
    (originalCoble_actual_W_source_hasNativeCofinalFrames K v t)
    (originalCoble_actual_W_target_hasNativeCofinalFrames K v d) U hU

end EPIPaperISexticProj.E0AlgebraicSpecialization
