import EPIPaperISexticOriginalCobleDVRActualGammaAReciprocalLiftCommonRead
import EPIPaperISexticOriginalCobleDVRSecondPhysicalAxisRestrictedCoefficients
import EPIPaperISexticOriginalCobleDVRSecondEulerActualCommonAffine

/-! The actual correction-square lift on a common first affine
has the original chosen off-A coefficient read, for the same
finite y or reciprocal x of the actual Γ_A frame. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev I (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V
private abbrev q (V : (Y K).affineOpens) := Ideal.Quotient.mk (I K V)
private abbrev ρ {U V : (Y K).affineOpens} (h : V≤U) := (originalCobleDVRSecondAffineRestriction K (v K) h).hom
private abbrev φ {U V : (Y K).affineOpens} (h : V≤U) := originalCobleDVRSecondNativeCentreRestriction K (v K) h
private abbrev T (b : Bool) := OriginalCobleDVRSecondPhysicalAxisChosenData K (v K) b
private abbrev W (b : Bool) := originalCobleDVRSecondEulerActualCommonBinaryOpen K b
private abbrev f (V : (Y K).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K (v K) V
private abbrev k (b : Bool) : Fin 2 := if b then 0 else 1

def originalCobleWActualMixedAxisDeltaLift
    (A : D K) (b : Bool) (V : (Y K).affineOpens) (h₀ : V≤U K A) : Γ(Y K,V.val) :=
  if b then (ρ K h₀ (originalCobleDVRActualGammaAReciprocalCoordinateLift K A))^2
  else (originalCobleDVRActualGammaAFrameCommonSection K A V h₀ A.y)^2

theorem original_Coble_W_actual_mixed_axis_delta_lift_read
    (A : D K) (b : Bool) (Z : T K b) (V : (Y K).affineOpens)
    (h₀ : V≤U K A) (h₁ : V≤Z.r.U) (hW : ⊤≤(f K V)⁻¹ᵁ W K b) :
    q K V (originalCobleWActualMixedAxisDeltaLift K A b V h₀) =
      φ K h₁ (((originalCobleDVRSecondPhysicalAxisChosenRead K (v K) b Z) Polynomial.X)^2) := by
  obtain ⟨_,hδ⟩ := originalCobleDVRSecondPhysicalAxis_restricted_correction_and_coordinate K (v K) b Z V h₁
    (W K b) hW (commonBinaryOpen_le_axis K b)
  cases b
  · obtain ⟨_,_,hy,_,_,_⟩ := originalCobleDVRActualGammaA_same_frame_common_euler_rows K A V h₀ (W K false) hW
      (originalCobleDVRSecondEulerActualCommonBinaryOpen_le_X K false)
      (originalCobleDVRSecondEulerActualCommonBinaryOpen_le_Z K false)
    let y := originalCobleDVRActualGammaAFrameCommonSection K A V h₀ A.y
    change q K V (y^2)=_
    exact ((map_pow (q K V) y 2).trans (congrArg (·^2) hy)).trans hδ.symm
  · have hx := original_Coble_DVR_GammaA_reciprocal_actual_native_lift_restricted_read K A V h₀ (W K true) hW
      (originalCobleDVRSecondEulerActualCommonBinaryOpen_le_X K true)
      (originalCobleDVRSecondEulerActualCommonBinaryOpen_le_Z K true)
    let x := ρ K h₀ (originalCobleDVRActualGammaAReciprocalCoordinateLift K A)
    change q K V (x^2)=_
    exact ((map_pow (q K V) x 2).trans (congrArg (·^2) hx)).trans hδ.symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
