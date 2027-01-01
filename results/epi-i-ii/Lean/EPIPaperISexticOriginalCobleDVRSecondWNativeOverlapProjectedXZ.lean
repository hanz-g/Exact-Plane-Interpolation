import EPIPaperISexticOriginalCobleDVRSecondWNativeOverlapBinaryStructuralTriangle
import EPIPaperISexticOriginalCobleDVRSecondGammaACommonAxisCoefficients
import EPIActualNativeComparedSignedFrameOnPhysicalOpen
import EPIPaperISexticOriginalCobleDVRSecondWNativeBinaryXZUnit

/-! The actual signed X/Z unit on a physical closed W overlap has the
literal readback of the same original binary coefficient on the
native centre quotient. All maps use the actual fixed native overlap. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open EPI.ActualSignedProjPulledFrames EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev p := originalCobleDVRSecondWToBinaryGamma K v
private abbrev e := originalCobleDVRSecondAxisNativeToBinary K v
private abbrev T (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalWToSecond K v ⁻¹ᵁ originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K v U t s
private abbrev Xo (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
private abbrev hf (i : Fin 2) := originalCobleDVRSecondWBinaryLiteralDegreeOne K i
attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion

def originalCobleWNativeOverlapProjectedXZUnit
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (B : (Proj (grade K)).Opens) (hB : ⊤ ≤ (e K v U) ⁻¹ᵁ B)
    (hZ : B ≤ Xo K 1) (hX : B ≤ Xo K 0) : (Γ((T K v U t s).toScheme,⊤))ˣ :=
  nativeProjectedSignedRatioAtTop (grade K) (p K v) (hf K 1) (hf K 0)
    B hZ hX (T K v U t s) (original_Coble_W_native_overlap_binary_axis_containment K v U t s B hB)

theorem original_Coble_W_native_overlap_projected_XZ_unit_read
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (B : (Proj (grade K)).Opens) (hB : ⊤ ≤ (e K v U) ⁻¹ᵁ B)
    (hZ : B ≤ Xo K 1) (hX : B ≤ Xo K 0) :
    let y := originalCobleWNativeOverlapProjectedXZUnit K v U t s B hB hZ hX
    originalCobleWNativeOverlapRead K v U t s (↑y : Γ((T K v U t s).toScheme,⊤)) =
      originalCobleWNativeOverlapBaseCoefficient K v U t s
        (originalCobleDVRSecondAxisNativePolyRead K v U B hB 1 hZ Polynomial.X) := by
  let V := T K v U t s
  let hT := original_Coble_W_native_overlap_binary_axis_containment K v U t s B hB
  let y := originalCobleWNativeOverlapProjectedXZUnit K v U t s B hB hZ hX
  let a := originalCobleGammaBinaryHomogeneousCoeff K 1 1 (MvPolynomial.X (0 : Fin 2)) (hf K 0) B hZ
  let read := originalCobleWNativeOverlapRead K v U t s
  let κ := originalCobleWNativeOverlapBaseCoefficient K v U t s
  have hY : (↑y : Γ(V.toScheme,⊤)) = V.topIso.inv ((p K v).appLE B V hT a) := rfl
  have h := ConcreteCategory.congr_hom
    (original_Coble_W_native_overlap_binary_structural_triangle K v U t s B hB) a
  have hAxis := originalCobleDVRSecondAxisNativePolyRead_X_is_literal_coefficient K v U B hB 1 hZ
  exact (congrArg read.hom hY).trans (h.trans (congrArg κ hAxis.symm))

end EPIPaperISexticProj.E0AlgebraicSpecialization
