import EPIPaperISexticOriginalCobleDVRSecondWNativeAmbientSignedFrameValue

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
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev x (i : Fin 2) : Poly K := MvPolynomial.X i

theorem originalCobleDVRSecondWNativeSignedAmbientFrame_XZ_transition (d q : ℕ)
    (U : (Proj (grade K)).Opens)
    (hZ : U ≤ Proj.basicOpen (grade K) (x K 1)) (hX : U ≤ Proj.basicOpen (grade K) (x K 0)) :
    let V := f K v ⁻¹ᵁ U
    let y := originalCobleDVRSecondWActualBinaryXZUnit K v U hZ hX
    (originalCobleDVRSecondWNativeSignedAmbientFrame K v d q 0 U hX).hom =
      (O V.toScheme).globalSectionsSmul (↑(y^(n d q)) : Γ(V.toScheme,⊤)) ≫
        (originalCobleDVRSecondWNativeSignedAmbientFrame K v d q 1 U hZ).hom := by
  rw [originalCobleDVRSecondWNativeSignedAmbientFrame_is_actual K v d q 0 U hX,
    originalCobleDVRSecondWNativeSignedAmbientFrame_is_actual K v d q 1 U hZ]
  exact actual_signed_Proj_pulled_frame_transition_using_ratio (grade K) (f K v) (A K v d q) (n d q)
    (originalCobleDVRSecondWNativeAmbientSignedIso K v d q) (originalCobleDVRSecondWBinaryLiteralDegreeOne K 1) (originalCobleDVRSecondWBinaryLiteralDegreeOne K 0) U hZ hX

end EPIPaperISexticProj.E0AlgebraicSpecialization
