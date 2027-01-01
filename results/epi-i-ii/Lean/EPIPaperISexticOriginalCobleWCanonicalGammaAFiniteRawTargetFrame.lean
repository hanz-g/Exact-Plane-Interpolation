import EPIPaperISexticOriginalCobleWCanonicalGammaAFiniteAtlasIndex
import EPIPaperISexticOriginalCobleActualEulerRawPrincipalFrames

/-! The very same actual canonical finite-cell target frame, compared
to the raw physical frame on its chosen whole original Γ_A chart.
The multiplier is exactly the signed horizontal coefficient H^d;
there is no additional exceptional/radius scalar. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame
open EPI.ActualNativeProductFrameReplacement
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A₀ K)
private abbrev U₀ := originalCobleDVRSecondAffineOldOpen K (v K) (U K)
private abbrev F := originalCobleDVRFirstGlued K (v K)
private abbrev p₀ : Cell.{u} := (⟨1⟩,⟨0⟩)
private abbrev T₁ := (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K) (Q K).s).val
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def originalCobleActualWCanonicalGammaAFiniteRawTargetFrame (d : ℕ) (x : F K) (hx : x ∈ (U K).val) :
    let D := originalCobleActualWCanonicalGammaAFinitePhysicalData K d x hx
    O D.physical.toScheme ≅ (B K (v K) d).restrict D.physical.ι :=
  let D := originalCobleActualWCanonicalGammaAFinitePhysicalData K d x hx
  restrictNativeFrame (B K (v K) d) (homOfLE D.inNative)
    (originalCobleDVRSecondW_target_frame_via_ambient K (v K) d (d/6) (T₁ K)
      (frameIso (originalCobleDVRSecondExtendingTarget K (v K) d (d/6)) (T₁ K)
        D.included.value D.included.basis))

theorem original_Coble_W_canonical_GammaA_finite_frame_read (d : ℕ)
    (x : F K) (hx : x ∈ (U K).val) :
    let D := originalCobleActualWCanonicalGammaAFinitePhysicalData K d x hx
    restrictNativeFrame (B K (v K) d) (homOfLE D.inCell)
      (originalCobleWCanonicalActualTargetFrames K d p₀) =
        originalCobleWNativePhysicalCellFrame K (v K) (z K) d p₀ D := by
  have h := original_Coble_W_canonical_actual_target_frame_read K d p₀
    (originalCobleWCanonicalGammaAFiniteAtlasIndex K d x hx)
  rw [original_Coble_W_canonical_GammaA_finite_data_eq K d x hx] at h
  exact h


end EPIPaperISexticProj.E0AlgebraicSpecialization
