import EPIPaperISexticOriginalCobleDVRSecondGlobalAmbientOpenPowerTransition
import EPIPaperISexticOriginalCobleDVRSecondGlobalExceptionalOverGamma

/-! The native quotient of the genuine degree-two Rees overlap is the
actual inverse image in the original W of the identical ambient overlap
arrow. The equation follows by pasting the three established squares. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev R (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  reesOverlap (I K v U) t s
private abbrev Q (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  R K v U t s ⧸ nativeExceptionalOverlapIdeal (I K v U) t s

abbrev originalCobleDVRSecondWNativeOverlapToW
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :
    Spec (CommRingCat.of (Q K v U t s)) ⟶ OriginalCobleDVRSecondGlobalExceptionalOverGamma K v :=
  (Spec.map (CommRingCat.ofHom (nativeExceptionalOverlapLeft (I K v U) t s)) ≫
    nativeExceptionalFibreChart (I K v U) t) ≫ originalCobleDVRSecondNativeExceptionalToGlobalW K v U

theorem originalCobleDVRSecondW_nativeOverlap_cartesian
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nativeExceptionalOverlapIdeal (I K v U) t s))))
      (originalCobleDVRSecondWNativeOverlapToW K v U t s)
      (originalCobleDVRSecondGlobalAmbientNativeOverlap K v U t s)
      (originalCobleDVRSecondGlobalWToSecond K v) := by
  let J := I K v U
  let L := Spec.map (CommRingCat.ofHom (reesOverlapLeftRing J t s))
  let j := ambientNativeChartArrow J t
  let b := originalCobleDVRSecondGlobalReesChart K v U
  have h := ((exceptionalNativeOverlap_left_cartesian J t s).paste_vert
      (nativeExceptionalFibreChart_cartesian J t).flip).paste_vert
      (originalCobleDVRSecondNativeExceptionalToGlobalW_cartesian K v U)
  have hA : (L ≫ j) ≫ b = originalCobleDVRSecondGlobalAmbientNativeOverlap K v U t s :=
    congrArg (fun z => z ≫ b) (ambientNativeOverlap_left J t s)
  rw [hA] at h
  exact h

end EPIPaperISexticProj.E0AlgebraicSpecialization
