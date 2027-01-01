import EPIPaperISexticOriginalCobleDVRFirstGenericMarkedCentre
import EPIPaperISexticOriginalCobleDVRGenericPlaneCartesian

/-! Pull the actual original affine X₀ parameterization to the actual
fraction-field plane, using the canonical polynomial fraction map.
Both Cartesian arrows, coefficient readback, and full standard
coordinate-open range are part of this construction. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane)
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K]
private abbrev R := PowerSeries K
private abbrev L := FractionRing (R K)
private abbrev P := MvPolynomial (Fin 2) (L K)
private abbrev m := Spec.map (CommRingCat.ofHom (originalCobleDVRGenericAffineCoefficient K))
private abbrev a := originalCobleDVRPlaneParameterization K
private abbrev p := originalCobleDVRGenericPlaneToDVR K
private abbrev c := Proj.toSpecCoeff (R := R K) (originalCobleDVRPlaneGrading K)
private abbrev cη := Proj.toSpecCoeff (R := L K) (MvPolynomial.homogeneousSubmodule (Fin 3) (L K))
private abbrev k := Spec.map (CommRingCat.ofHom (algebraMap (R K) (L K)))
private abbrev uη := Spec.map (CommRingCat.ofHom (MvPolynomial.C : L K →+* P K))

private theorem planeAffineComm :
    (m K≫a K)≫c K=uη K≫k K := by
  rw [Category.assoc, originalCobleDVRPlaneParameterization_over_base K]
  exact (originalCobleDVRGenericAffineCoefficient_cartesian K).w

def originalCobleDVRGenericPlaneParameterization :
    Spec (CommRingCat.of (P K)) ⟶ OriginalCobleDVRGenericPlane K :=
  (originalCobleDVRGenericPlane_cartesian K).lift (m K≫a K) (uη K) (planeAffineComm K)

theorem originalCobleDVRGenericPlaneParameterization_over_DVR :
    originalCobleDVRGenericPlaneParameterization K≫p K=m K≫a K :=
  (originalCobleDVRGenericPlane_cartesian K).lift_fst _ _ _

theorem originalCobleDVRGenericPlaneParameterization_over_field :
    originalCobleDVRGenericPlaneParameterization K≫cη K=uη K :=
  (originalCobleDVRGenericPlane_cartesian K).lift_snd _ _ _

theorem originalCobleDVRGenericPlane_Xzero_cartesian :
    IsPullback (m K) (originalCobleDVRGenericPlaneParameterization K) (a K) (p K) := by
  let e := originalCobleDVRGenericPlaneParameterization K
  have h := originalCobleDVRGenericAffineCoefficient_cartesian K
  have hOuter : IsPullback (m K) (e≫cη K) (a K≫c K) (k K) := by
    rw [originalCobleDVRGenericPlaneParameterization_over_field K,
      originalCobleDVRPlaneParameterization_over_base K]
    exact h
  exact hOuter.of_bot (originalCobleDVRGenericPlaneParameterization_over_DVR K).symm
    (originalCobleDVRGenericPlane_cartesian K)

theorem originalCobleDVRGenericPlaneParameterization_isOpenImmersion :
    IsOpenImmersion (originalCobleDVRGenericPlaneParameterization K) := by
  let _ : IsOpenImmersion (a K) := originalCobleDVRPlaneParameterization_isOpenImmersion K
  let H := originalCobleDVRGenericPlane_Xzero_cartesian K
  let e := H.isoPullback
  have he : e.hom≫pullback.snd (a K) (p K) = originalCobleDVRGenericPlaneParameterization K :=
    H.isoPullback_hom_snd
  let _ : IsIso e.hom := e.isIso_hom
  exact (congrArg (fun f => IsOpenImmersion f) he).mp
    (IsOpenImmersion.comp e.hom (pullback.snd (a K) (p K)))

theorem originalCobleDVRGenericPlaneParameterization_range :
    let _ := originalCobleDVRGenericPlaneParameterization_isOpenImmersion K
    (originalCobleDVRGenericPlaneParameterization K).opensRange =
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) (L K)) (MvPolynomial.X (0 : Fin 3)) := by
  let _ : IsOpenImmersion (a K) := originalCobleDVRPlaneParameterization_isOpenImmersion K
  let _ : IsOpenImmersion (originalCobleDVRGenericPlaneParameterization K) :=
    originalCobleDVRGenericPlaneParameterization_isOpenImmersion K
  let H := originalCobleDVRGenericPlane_Xzero_cartesian K
  let e := H.isoPullback
  let _ : IsIso e.hom := e.isIso_hom
  have he : e.hom≫pullback.snd (a K) (p K) = originalCobleDVRGenericPlaneParameterization K :=
    H.isoPullback_hom_snd
  have hA : (a K).opensRange = originalCobleDVRPlane_X₀Open K :=
    TopologicalSpace.Opens.ext (originalCobleDVRPlaneParameterization_range K)
  have hB : (p K) ⁻¹ᵁ (a K).opensRange =
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) (L K)) (MvPolynomial.X (0 : Fin 3)) :=
    (congrArg (fun W => (p K) ⁻¹ᵁ W) hA).trans (originalCobleDVRGenericPlane_preimage_coordinate K 0)
  have hr : (e.hom≫pullback.snd (a K) (p K)).opensRange =
      (originalCobleDVRGenericPlaneParameterization K).opensRange := by
    apply SetLike.coe_injective
    change Set.range (e.hom≫pullback.snd (a K) (p K)) =
      Set.range (originalCobleDVRGenericPlaneParameterization K)
    exact congrArg (fun h : Spec (CommRingCat.of (P K)) ⟶ OriginalCobleDVRGenericPlane K =>
      Set.range h) he
  exact hr.symm.trans ((Scheme.Hom.opensRange_comp_of_isIso e.hom _).trans
      ((Scheme.Hom.opensRange_pullbackSnd (a K) (p K)).trans hB))

end EPIPaperISexticProj.E0AlgebraicSpecialization
