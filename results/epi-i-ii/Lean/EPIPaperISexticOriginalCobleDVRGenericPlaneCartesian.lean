import EPIPaperISexticOriginalCobleDVRPlaneCartesian
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! The actual same polynomial projective plane over the fraction field
of the original DVR. The canonical graded coefficient map fixes all
three coordinates. The actual whole coefficient square is Cartesian. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K]
private abbrev R := PowerSeries K
private abbrev L := FractionRing (R K)
private abbrev A (R : Type u) [CommRing R] := MvPolynomial (Fin 3) R
private abbrev G (R : Type u) [CommRing R] := MvPolynomial.homogeneousSubmodule (Fin 3) R

abbrev OriginalCobleDVRGenericPlane := Proj (G (L K))
def originalCobleDVRGenericPlaneGradedMap : originalCobleDVRPlaneGrading K →+*ᵍ G (L K) where
  toRingHom := MvPolynomial.map (σ := Fin 3) (algebraMap (R K) (L K))
  map_mem := fun h =>
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
      (((MvPolynomial.mem_homogeneousSubmodule _ _).mp h).map (algebraMap (R K) (L K)))

private theorem genericPlane_commutes (r : R K) :
    originalCobleDVRGenericPlaneGradedMap K (algebraMap (R K) (A (R K)) r) =
      algebraMap (R K) (A (L K)) r :=
  MvPolynomial.map_C _ _

private theorem genericPlane_isBaseChange :
    IsBaseChange (L K)
      ({ toRingHom := (originalCobleDVRGenericPlaneGradedMap K).toRingHom
         commutes' := genericPlane_commutes K } : A (R K) →ₐ[R K] A (L K)).toLinearMap := by
  refine IsBaseChange.of_equiv (MvPolynomial.algebraTensorAlgEquiv (σ := Fin 3) (R K) (L K)).toLinearEquiv ?_
  intro p
  change (MvPolynomial.algebraTensorAlgEquiv (σ := Fin 3) (R K) (L K))
      (1 ⊗ₜ[R K] p) = MvPolynomial.map (σ := Fin 3) (algebraMap (R K) (L K)) p
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]

theorem originalCobleDVRGenericPlaneGradedMap_relevant :
    HomogeneousIdeal.irrelevant (G (L K)) ≤
      (HomogeneousIdeal.irrelevant (originalCobleDVRPlaneGrading K)).map
        (originalCobleDVRGenericPlaneGradedMap K) :=
  HomogeneousIdeal.irrelevant_le_map_of_isBaseChange
    (G (R K)) (originalCobleDVRGenericPlaneGradedMap K)
      (genericPlane_commutes K) (genericPlane_isBaseChange K)

abbrev originalCobleDVRGenericPlaneToDVR : OriginalCobleDVRGenericPlane K ⟶ originalCobleDVRPlane K :=
  Proj.map (originalCobleDVRGenericPlaneGradedMap K) (originalCobleDVRGenericPlaneGradedMap_relevant K)

theorem originalCobleDVRGenericPlane_cartesian :
    IsPullback (originalCobleDVRGenericPlaneToDVR K)
      (Proj.toSpecCoeff (R := L K) (G (L K)))
      (Proj.toSpecCoeff (R := R K) (originalCobleDVRPlaneGrading K))
      (Spec.map (CommRingCat.ofHom (algebraMap (R K) (L K)))) :=
  Proj.isPullback_map_of_isBaseChange (G (R K)) (originalCobleDVRGenericPlaneGradedMap K)
    (genericPlane_commutes K) (genericPlane_isBaseChange K)

theorem originalCobleDVRGenericPlane_preimage_coordinate (i : Fin 3) :
    originalCobleDVRGenericPlaneToDVR K ⁻¹ᵁ
      Proj.basicOpen (originalCobleDVRPlaneGrading K) (MvPolynomial.X i) =
      Proj.basicOpen (G (L K)) (MvPolynomial.X i) := by
  let f := originalCobleDVRGenericPlaneGradedMap K
  have hX : f (MvPolynomial.X i) = MvPolynomial.X i := MvPolynomial.map_X _ _
  change Proj.map f _ ⁻¹ᵁ Proj.basicOpen (G (R K)) (MvPolynomial.X i) = _
  exact (Proj.map_preimage_basicOpen f _ _).trans (congrArg (Proj.basicOpen (G (L K))) hX)

end EPIPaperISexticProj.E0AlgebraicSpecialization
