import EPIPaperISexticOriginalCobleDVRSecondWBinaryHorizontalModules
import EPIActualSignedProjPulledRatioFrame

noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualSignedProjPulledFrames EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev f := originalCobleDVRSecondWToBinaryGamma K v
private abbrev x (i : Fin 2) : Poly K := MvPolynomial.X i

omit [CharZero K] [IsAlgClosed K] in
theorem originalCobleDVRSecondWBinaryLiteralDegreeOne (i : Fin 2) : x K i ∈ grade K 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K i)

abbrev originalCobleDVRSecondWActualBinaryXZUnit (U : (Proj (grade K)).Opens)
    (hZ : U ≤ Proj.basicOpen (grade K) (x K 1)) (hX : U ≤ Proj.basicOpen (grade K) (x K 0)) :
    (Γ((f K v ⁻¹ᵁ U).toScheme,⊤))ˣ :=
  actualPulledOrderedRatioUnit (grade K) (f K v) (originalCobleDVRSecondWBinaryLiteralDegreeOne K 1) (originalCobleDVRSecondWBinaryLiteralDegreeOne K 0) U hZ hX

theorem originalCobleDVRSecondWActualBinaryXZUnit_pow (U : (Proj (grade K)).Opens)
    (hZ : U ≤ Proj.basicOpen (grade K) (x K 1)) (hX : U ≤ Proj.basicOpen (grade K) (x K 0))
    (j : ℤ) :
    (↑((originalCobleDVRSecondWActualBinaryXZUnit K v U hZ hX)^j) :
      Γ((f K v ⁻¹ᵁ U).toScheme,⊤)) =
    (morphismRestrict (f K v) U).appTop (U.topIso.inv
      (↑((signedOrderedRatioUnit (grade K) (originalCobleDVRSecondWBinaryLiteralDegreeOne K 1) (originalCobleDVRSecondWBinaryLiteralDegreeOne K 0) U hZ hX)^j) : Γ(Proj (grade K),U))) := by
  exact actualPulledOrderedRatioUnit_pow (grade K) (f K v) (originalCobleDVRSecondWBinaryLiteralDegreeOne K 1) (originalCobleDVRSecondWBinaryLiteralDegreeOne K 0) U hZ hX j

end EPIPaperISexticProj.E0AlgebraicSpecialization
