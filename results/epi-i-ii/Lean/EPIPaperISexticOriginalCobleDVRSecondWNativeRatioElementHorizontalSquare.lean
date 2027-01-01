import EPIPaperISexticOriginalCobleDVRSecondWNativeOverlapProjectedXZ
import EPIPaperISexticOriginalCobleDVRSecondWNativeOverlapRatioElementConormalSquare

/-! Same actual W native ratio equals the square of the true signed
horizontal base coordinate whenever the physical same rows scale by
that actual lift modulo I². All cancellation is on the certified
original quotient readback; no guessed scalar or alternate model. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart EPI.ActualAffineOpenPullbackCoefficient
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev e := originalCobleDVRSecondAxisNativeToBinary K v
private abbrev T (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalWToSecond K v ⁻¹ᵁ originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K v U t s
private abbrev Xo (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
private abbrev Q (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  reesOverlap (I K v U) t s ⧸ nativeExceptionalOverlapIdeal (I K v U) t s
attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion

theorem original_Coble_W_native_ratio_element_is_projected_XZ_square
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (B : (Proj (grade K)).Opens) (hB : ⊤ ≤ (e K v U) ⁻¹ᵁ B)
    (hZ : B ≤ Xo K 1) (hX : B ≤ Xo K 0)
    (a : Γ(Y K v,U.val))
    (hq : Ideal.Quotient.mk (I K v U) a =
      originalCobleDVRSecondAxisNativePolyRead K v U B hB 1 hZ Polynomial.X)
    (hs : s.val-a^2*t.val ∈ (I K v U)^2) :
    let D := originalCobleWNativeOverlapRatioElementData K v U t s
    let y := originalCobleWNativeOverlapProjectedXZUnit K v U t s B hB hZ hX
    D.closed = (↑y : Γ((T K v U t s).toScheme,⊤))^2 := by
  let D := originalCobleWNativeOverlapRatioElementData K v U t s
  let y := originalCobleWNativeOverlapProjectedXZUnit K v U t s B hB hZ hX
  let read := originalCobleWNativeOverlapRead K v U t s
  let κ := originalCobleWNativeOverlapBaseCoefficient K v U t s
  have hY : read (↑y : Γ((T K v U t s).toScheme,⊤)) =
      nativeExceptionalOverviewCoefficient (I K v U) t s a :=
    (original_Coble_W_native_overlap_projected_XZ_unit_read K v U t s B hB hZ hX).trans
      (congrArg κ hq.symm)
  have hS := original_Coble_W_ratio_element_read_conormal_square K v U t s a hs
  have hInj : Function.Injective read.hom :=
    (originalCobleWNativeOverlapCoordinateData K v U t s).read_injective
      (originalCobleDVRSecondGlobalAmbientNativeOverlap K v U t s)
      (originalCobleDVRSecondWNativeOverlapToW K v U t s)
      (originalCobleDVRSecondGlobalWToSecond K v)
      (originalCobleDVRSecondWNativeOverlapQuotientMap K v U t s)
  apply hInj
  exact hS.trans ((congrArg (fun x : Q K v U t s => x^2) hY).symm.trans
    (map_pow read.hom (↑y : Γ((T K v U t s).toScheme,⊤)) 2).symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
