import EPIPaperICobleStandardBinaryProjCoefficient
import EPIPaperICobleStandardBinaryProjDehom
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! The genuine coordinate-preserving scalar map between the pinned binary
Proj models, and its Cartesian square. This is the local W projection
construction once an actual two-index Euler basis is supplied. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K D : Type u) [CommRing K] [CommRing D] [Algebra K D]
private abbrev A (R : Type u) [CommRing R] := MvPolynomial (Fin 2) R
private abbrev G (R : Type u) [CommRing R] := MvPolynomial.homogeneousSubmodule (Fin 2) R

def standardBinaryScalarGradedMap : G K →+*ᵍ G D where
  toRingHom := MvPolynomial.map (σ := Fin 2) (algebraMap K D)
  map_mem := fun h =>
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
      (((MvPolynomial.mem_homogeneousSubmodule _ _).mp h).map (algebraMap K D))

private theorem standardBinaryScalar_commutes (k : K) :
    standardBinaryScalarGradedMap K D (algebraMap K (A K) k) = algebraMap K (A D) k :=
  MvPolynomial.map_C _ _

private theorem standardBinaryScalar_isBaseChange :
    IsBaseChange D
      ({ toRingHom := (standardBinaryScalarGradedMap K D).toRingHom
         commutes' := standardBinaryScalar_commutes K D } : A K →ₐ[K] A D).toLinearMap := by
  refine IsBaseChange.of_equiv (MvPolynomial.algebraTensorAlgEquiv (σ := Fin 2) K D).toLinearEquiv ?_
  intro p
  change (MvPolynomial.algebraTensorAlgEquiv (σ := Fin 2) K D) (1 ⊗ₜ[K] p) =
    MvPolynomial.map (σ := Fin 2) (algebraMap K D) p
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]

def standardBinaryScalarProjection : standardBinaryProj D ⟶ standardBinaryProj K :=
  Proj.map (standardBinaryScalarGradedMap K D)
    (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange (G K) (standardBinaryScalarGradedMap K D)
      (standardBinaryScalar_commutes K D) (standardBinaryScalar_isBaseChange K D))

theorem standardBinaryScalarProjection_cartesian :
    IsPullback (standardBinaryScalarProjection K D) (standardBinaryProjection D)
      (standardBinaryProjection K) (Spec.map (CommRingCat.ofHom (algebraMap K D))) :=
  Proj.isPullback_map_of_isBaseChange (G K) (standardBinaryScalarGradedMap K D)
    (standardBinaryScalar_commutes K D) (standardBinaryScalar_isBaseChange K D)

theorem standardBinaryScalarProjection_preimage_coordinate (i : Fin 2) :
    standardBinaryScalarProjection K D ⁻¹ᵁ Proj.basicOpen (G K) (MvPolynomial.X i) =
      Proj.basicOpen (G D) (MvPolynomial.X i) := by
  let f := standardBinaryScalarGradedMap K D
  have hX : f (MvPolynomial.X i) = MvPolynomial.X i := MvPolynomial.map_X _ _
  change Proj.map f _ ⁻¹ᵁ Proj.basicOpen (G K) (MvPolynomial.X i) = _
  exact (Proj.map_preimage_basicOpen f _ _).trans (congrArg (Proj.basicOpen (G D)) hX)

end EPIPaperI.CobleSecondBlowupChart
