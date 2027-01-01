import EPIPaperISexticOriginalCobleDVRSecondWNativeRatioHorizontalPhysicalRefinement
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart EPI.ActualAffineOpenPullbackCoefficient
open EPI.ActualSignedProjPulledFrames
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev e := originalCobleDVRSecondAxisNativeToBinary K v
private abbrev p := originalCobleDVRSecondWToBinaryGamma K v
private abbrev T (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalWToSecond K v ⁻¹ᵁ originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K v U t s
private abbrev Xo (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
private abbrev hf (i : Fin 2) := originalCobleDVRSecondWBinaryLiteralDegreeOne K i
attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion

set_option maxRecDepth 1600 in
theorem literal_original_W_native_ratio_square_uses_canonical_ambient_unit_on_true_refinement
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (B : (Proj (grade K)).Opens) (hB : ⊤ ≤ (e K v U) ⁻¹ᵁ B)
    (hZ : B ≤ Xo K 1) (hX : B ≤ Xo K 0)
    (a : Γ(Y K v,U.val))
    (hq : Ideal.Quotient.mk (I K v U) a =
      originalCobleDVRSecondAxisNativePolyRead K v U B hB 1 hZ Polynomial.X)
    (hs : s.val-a^2*t.val ∈ (I K v U)^2)
    (S : (W K v).Opens) (l : S ≤ T K v U t s)
    (hY : S ≤ (p K v) ⁻¹ᵁ (Xo K 1 ⊓ Xo K 0)) (d q : ℕ) :
    let D := originalCobleWNativeOverlapRatioElementData K v U t s
    let P := originalCobleWCanonicalAmbientPhysicalPairData K v d q S hY
    ((W K v).homOfLE l).appTop D.closed = (↑P.coordinate : Γ(S.toScheme,⊤))^2 :=
  (original_Coble_W_native_ratio_horizontal_physical_refine K v U t s B hB hZ hX a hq hs S l hY).trans
    (congrArg (fun y : (Γ(S.toScheme,⊤))ˣ => (↑y : Γ(S.toScheme,⊤))^2)
      (original_Coble_W_physical_ambient_pair_coordinate_is_actual_XZ K v d q S hY).symm)
end EPIPaperISexticProj.E0AlgebraicSpecialization
