import EPIPaperISexticOriginalCobleDVRSecondWAmbientSignedComparison
import EPIPaperISexticOriginalCobleDVRSecondWNativeBinaryXZUnit

noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualSignedProjPulledFrames EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev f := originalCobleDVRSecondWToBinaryGamma K v
private abbrev c := originalCobleDVRSecondCentralToGlobal K v
private abbrev w := originalCobleDVRSecondGlobalWToCentral K v
private abbrev A (d q : ℕ) := (pullback (w K v)).obj
  ((pullback (c K v)).obj (originalCobleDVRSecondExtendingAmbient K v d q))
private abbrev n (d q : ℕ) : ℤ := (((6*d : ℕ) : ℤ) - ((40*q : ℕ) : ℤ))
private abbrev x (i : Fin 2) : Poly K := MvPolynomial.X i

def originalCobleDVRSecondWNativeSignedAmbientFrame (d q : ℕ) (i : Fin 2)
    (U : (Proj (grade K)).Opens) (h : U ≤ Proj.basicOpen (grade K) (x K i)) :=
  actualSignedProjPulledFrame (grade K) (f K v) (A K v d q) (n d q)
    (originalCobleDVRSecondWNativeAmbientSignedIso K v d q) (originalCobleDVRSecondWBinaryLiteralDegreeOne K i) U h

theorem originalCobleDVRSecondWNativeSignedAmbientFrame_is_actual
    (d q : ℕ) (i : Fin 2) (U : (Proj (grade K)).Opens)
    (h : U ≤ Proj.basicOpen (grade K) (x K i)) :
    originalCobleDVRSecondWNativeSignedAmbientFrame K v d q i U h =
      actualSignedProjPulledFrame (grade K) (f K v) (A K v d q) (n d q)
        (originalCobleDVRSecondWNativeAmbientSignedIso K v d q)
        (originalCobleDVRSecondWBinaryLiteralDegreeOne K i) U h := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
