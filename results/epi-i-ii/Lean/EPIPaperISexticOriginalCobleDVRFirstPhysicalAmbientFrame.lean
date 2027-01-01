import EPIPaperISexticOriginalCobleDVRSecondNativeExtendingModules
import EPIProjSignedHomogeneousShiftPower
import EPIActualPullbackOpenFrame
import EPIActualIdealTimesModuleRegularFrame
import EPIActualOpenNativeCofinalExceptionalFrames

/-! A genuine raw ambient basis on the supplied first affine. No
canonical signed scalar is asserted; the normalized target replacement
uses the true signed W frame on the closed overlap. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame EPI.ActualIdealTimesRegularFrame
open EPI.ActualPullbackOpenFrame EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev J := originalCobleDVRFirstMarkedExceptionalIdeal K v
private abbrev p := originalCobleDVRFirstProjection K v
private abbrev G := originalCobleDVRPlaneGrading K
private abbrev H (i : Fin 3) := Proj.basicOpen (G K) (MvPolynomial.X i : MvPolynomial (Fin 3) (PowerSeries K))
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def original_Coble_DVR_first_physical_ambient_frame
    (U : (F K v).affineOpens) (i : Fin 3)
    (hi : (MvPolynomial.X i : MvPolynomial (Fin 3) (PowerSeries K)) ∈ G K 1)
    (hU : U.val ≤ (p K v) ⁻¹ᵁ H K i)
    (u : Γ(F K v,U.val)) (hu : IsSMulRegular Γ(F K v,U.val) u)
    (hJ : (J K v).ideal U = Ideal.span (Set.singleton u)) (d m : ℕ) :
    O U.val.toScheme ≅ (originalCobleDVRFirstMarkedPlaneTwist K v d m).restrict U.val.ι := by
  let L := Proj.twistingSheaf (G K) (d : ℤ)
  let M := originalCobleDVRFirstPulledPlaneTwist K v d
  let e := signedNativeChartFrame (G K) hi (H K i) le_rfl (d : ℤ)
  let e' := pullbackOpenFrame (p K v) (H K i) L e
  let E := restrictNativeFrame M (homOfLE hU) e'
  have hm : ((J K v)^m).ideal U = Ideal.span (Set.singleton (u^m)) := by
    change (J K v).ideal U ^ m = _
    rw [hJ]
    exact Ideal.span_singleton_pow u m
  let h := exists_actualIdealTimesModule_regular_frame ((J K v)^m) M U (u^m)
      (IsSMulRegular.pow m hu) hm E
  exact frameIso (originalCobleDVRFirstMarkedPlaneTwist K v d m) U
    (Classical.choose h) (Classical.choose_spec h).2

end EPIPaperISexticProj.E0AlgebraicSpecialization
