import EPIPaperISexticOriginalCobleDVRFirstPhysicalAmbientFrame
import EPIActualNativeSectionFrameRestrictionIdentity

/-! Read the literal included section of the SAME physical first
product frame used by the actual canonical W atlas. Its coefficient
is u^m, with the supplied genuine radius, and the actual signed
plane coordinate frame; no replacement local primitive. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPIPaperISexticProj
open EPI.ActualNativeRegularProductPullback EPI.ActualIdealTimesRegularFrame
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualNativeLaurentChartReadback
open EPI.ActualNativeSectionSubopenFrame EPI.ProjSignedHomogeneousShift EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev J := originalCobleDVRFirstMarkedExceptionalIdeal K v
private abbrev p := originalCobleDVRFirstProjection K v
private abbrev G := originalCobleDVRPlaneGrading K
private abbrev H (i : Fin 3) := Proj.basicOpen (G K) (MvPolynomial.X i : MvPolynomial (Fin 3) (PowerSeries K))
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def originalCobleDVRFirstPhysicalPlaneFrame
    (U : (F K v).affineOpens) (i : Fin 3)
    (hi : (MvPolynomial.X i : MvPolynomial (Fin 3) (PowerSeries K)) ∈ G K 1)
    (hU : U.val ≤ (p K v) ⁻¹ᵁ H K i) (d : ℕ) :
    O U.val.toScheme ≅ (originalCobleDVRFirstPulledPlaneTwist K v d).restrict U.val.ι :=
  let L := Proj.twistingSheaf (G K) (d : ℤ)
  let M := originalCobleDVRFirstPulledPlaneTwist K v d
  let e := signedNativeChartFrame (G K) hi (H K i) le_rfl (d : ℤ)
  let e' := pullbackOpenFrame (p K v) (H K i) L e
  restrictNativeFrame M (homOfLE hU) e'

theorem original_Coble_DVR_first_physical_ambient_frame_included_value
    (U : (F K v).affineOpens) (i : Fin 3)
    (hi : (MvPolynomial.X i : MvPolynomial (Fin 3) (PowerSeries K)) ∈ G K 1)
    (hU : U.val ≤ (p K v) ⁻¹ᵁ H K i)
    (u : Γ(F K v,U.val)) (hu : IsSMulRegular Γ(F K v,U.val) u)
    (hJ : (J K v).ideal U = Ideal.span (Set.singleton u)) (d m : ℕ) :
    let M := originalCobleDVRFirstPulledPlaneTwist K v d
    let P := originalCobleDVRFirstMarkedPlaneTwist K v d m
    (productι ((J K v)^m) M).app U.val
      (ambientCompatibleFrameSection P U.val
        (original_Coble_DVR_first_physical_ambient_frame K v U i hi hU u hu hJ d m)) =
      u^m • ambientCompatibleFrameSection M U.val (originalCobleDVRFirstPhysicalPlaneFrame K v U i hi hU d) := by
  let M := originalCobleDVRFirstPulledPlaneTwist K v d
  let P := originalCobleDVRFirstMarkedPlaneTwist K v d m
  let E := originalCobleDVRFirstPhysicalPlaneFrame K v U i hi hU d
  have hm : ((J K v)^m).ideal U = Ideal.span (Set.singleton (u^m)) := by
    change ((J K v).ideal U)^m = _
    rw [hJ]
    exact Ideal.span_singleton_pow u m
  let h := exists_actualIdealTimesModule_regular_frame ((J K v)^m) M U (u^m)
    (IsSMulRegular.pow m hu) hm E
  let s := Classical.choose h
  let hs := Classical.choose_spec h
  have hFrame : original_Coble_DVR_first_physical_ambient_frame K v U i hi hU u hu hJ d m =
      frameIso P U.val s hs.2 := rfl
  exact (congrArg ((productι ((J K v)^m) M).app U.val).hom
    ((congrArg (ambientCompatibleFrameSection P U.val) hFrame).trans
      (actual_section_frame_ambient_value P U.val s hs.2))).trans hs.1

end EPIPaperISexticProj.E0AlgebraicSpecialization
