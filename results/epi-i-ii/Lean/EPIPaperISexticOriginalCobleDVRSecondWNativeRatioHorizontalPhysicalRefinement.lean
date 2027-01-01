import EPIPaperISexticOriginalCobleDVRSecondWNativeRatioElementHorizontalSquare
import EPIPaperISexticOriginalCobleDVRSecondWCanonicalAmbientPhysicalFrameReadback
import EPIActualNativeProjectedSignedRatioRefinement

/-! Restrict the exact native exceptional ratio square on the actual
overlap to any physical refinement. It is the square of the *same*
canonical ambient projected X/Z unit, even if the coefficient read
was made on a different smaller base overlap B. -/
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
theorem original_Coble_W_native_ratio_horizontal_physical_refine
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (B : (Proj (grade K)).Opens) (hB : ⊤ ≤ (e K v U) ⁻¹ᵁ B)
    (hZ : B ≤ Xo K 1) (hX : B ≤ Xo K 0)
    (a : Γ(Y K v,U.val))
    (hq : Ideal.Quotient.mk (I K v U) a =
      originalCobleDVRSecondAxisNativePolyRead K v U B hB 1 hZ Polynomial.X)
    (hs : s.val-a^2*t.val ∈ (I K v U)^2)
    (S : (W K v).Opens) (l : S ≤ T K v U t s)
    (hY : S ≤ (p K v) ⁻¹ᵁ (Xo K 1 ⊓ Xo K 0)) :
    let D := originalCobleWNativeOverlapRatioElementData K v U t s
    ((W K v).homOfLE l).appTop D.closed =
      (↑(originalCobleWCanonicalAmbientXZUnitOnPhysicalOpen K v S hY) : Γ(S.toScheme,⊤))^2 := by
  let V := T K v U t s
  let D := originalCobleWNativeOverlapRatioElementData K v U t s
  let y := originalCobleWNativeOverlapProjectedXZUnit K v U t s B hB hZ hX
  let z := originalCobleWCanonicalAmbientXZUnitOnPhysicalOpen K v S hY
  let hV := original_Coble_W_native_overlap_binary_axis_containment K v U t s B hB
  let ρ := ((W K v).homOfLE l).appTop
  have h₁ := native_projected_signed_ratio_top_restrict (grade K) (p K v)
    (hf K 1) (hf K 0) B hZ hX V S hV l
  have h₂ := native_projected_signed_ratio_top_base_refine (grade K) (p K v)
    (hf K 1) (hf K 0) (Xo K 1 ⊓ Xo K 0) B inf_le_left inf_le_right
    (le_inf hZ hX) S (l.trans hV)
  have hu : Units.map ρ.hom.toMonoidHom y = z := h₁.trans h₂.symm
  have hcoe : ρ (↑y : Γ(V.toScheme,⊤)) = (↑z : Γ(S.toScheme,⊤)) :=
    congrArg (fun w : (Γ(S.toScheme,⊤))ˣ => (↑w : Γ(S.toScheme,⊤))) hu
  have hsq := original_Coble_W_native_ratio_element_is_projected_XZ_square K v U t s B hB hZ hX a hq hs
  exact (congrArg ρ.hom hsq).trans ((map_pow ρ.hom (↑y : Γ(V.toScheme,⊤)) 2).trans
    (congrArg (fun r : Γ(S.toScheme,⊤) => r^2) hcoe))

end EPIPaperISexticProj.E0AlgebraicSpecialization
