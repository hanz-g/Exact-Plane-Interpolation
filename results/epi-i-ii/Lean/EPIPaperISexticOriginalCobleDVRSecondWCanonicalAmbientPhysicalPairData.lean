import EPIPaperISexticOriginalCobleDVRSecondWNativeAmbientSignedFrames
import EPIActualNativeComparedSignedPhysicalPairData

/-! Fixed signed frame pair on the true original W physical open.
Same exact original comparison MW ≅ p_y^*O(6d−40q). -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualSignedProjPulledFrames
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev f := originalCobleDVRSecondWToBinaryGamma K v
private abbrev c := originalCobleDVRSecondCentralToGlobal K v
private abbrev w := originalCobleDVRSecondGlobalWToCentral K v
private abbrev MW (d q : ℕ) := (pullback (w K v)).obj
  ((pullback (c K v)).obj (originalCobleDVRSecondExtendingAmbient K v d q))
private abbrev n (d q : ℕ) : ℤ := (((6*d : ℕ) : ℤ) - ((40*q : ℕ) : ℤ))
private abbrev Xo (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
private abbrev U := Xo K 1 ⊓ Xo K 0

def originalCobleWCanonicalAmbientPhysicalPairData (d q : ℕ) (T : (W K v).Opens)
    (hT : T ≤ (f K v) ⁻¹ᵁ U K) : NativeSignedPhysicalPairData (MW K v d q) T (n d q) :=
  nativeSignedPhysicalPairData (grade K) (f K v) (MW K v d q) (n d q)
    (originalCobleDVRSecondWNativeAmbientSignedIso K v d q)
    (originalCobleDVRSecondWBinaryLiteralDegreeOne K 1) (originalCobleDVRSecondWBinaryLiteralDegreeOne K 0)
    (U K) inf_le_left inf_le_right T hT

end EPIPaperISexticProj.E0AlgebraicSpecialization
