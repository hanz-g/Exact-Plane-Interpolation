import EPIPaperISexticOriginalCobleDVRSecondWNativeSourceSignedIso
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
private abbrev A (t : ℕ) := (pullback (w K v)).obj
  ((pullback (c K v)).obj (originalCobleDVRSecondExtendingSource K v t))
private abbrev n (t : ℕ) : ℤ := -((20*t : ℕ) : ℤ)
private abbrev x (i : Fin 2) : Poly K := MvPolynomial.X i

def originalCobleDVRSecondWNativeSignedSourceFrame (t : ℕ) (i : Fin 2)
    (U : (Proj (grade K)).Opens) (h : U ≤ Proj.basicOpen (grade K) (x K i)) :=
  actualSignedProjPulledFrame (grade K) (f K v) (A K v t) (n t)
    (originalCobleDVRSecondWNativeSourceSignedIso K v t) (originalCobleDVRSecondWBinaryLiteralDegreeOne K i) U h

theorem originalCobleDVRSecondWNativeSignedSourceFrame_is_actual
    (t : ℕ) (i : Fin 2) (U : (Proj (grade K)).Opens)
    (h : U ≤ Proj.basicOpen (grade K) (x K i)) :
    originalCobleDVRSecondWNativeSignedSourceFrame K v t i U h =
      actualSignedProjPulledFrame (grade K) (f K v) (A K v t) (n t)
        (originalCobleDVRSecondWNativeSourceSignedIso K v t)
        (originalCobleDVRSecondWBinaryLiteralDegreeOne K i) U h := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
