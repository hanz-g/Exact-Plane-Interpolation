import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Exact ordinary polynomial projective space coefficient base change
for arbitrary finite label type, the same actual map used in the
previous binary and plane constructions. This is required to keep
global Rees projective coordinates over the actual affine base. -/
namespace EPI.ActualPolynomialProjectiveBaseChange
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u w

attribute [local instance] MvPolynomial.gradedAlgebra
variable (σ : Type w) (R S : Type (max u w)) [CommRing R] [CommRing S] [Algebra R S]
private abbrev P (σ : Type w) (A : Type (max u w)) [CommRing A] := MvPolynomial σ A
private abbrev G (σ : Type w) (A : Type (max u w)) [CommRing A] :=
  MvPolynomial.homogeneousSubmodule σ A

def nativePolynomialProjectiveScalarGradedMap : G σ R →+*ᵍ G σ S where
  toRingHom := MvPolynomial.map (σ := σ) (algebraMap R S)
  map_mem := fun h => (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
    (((MvPolynomial.mem_homogeneousSubmodule _ _).mp h).map (algebraMap R S))

private theorem native_scalar_commutes (r : R) :
    nativePolynomialProjectiveScalarGradedMap σ R S (algebraMap R (P σ R) r) =
      algebraMap R (P σ S) r :=
  MvPolynomial.map_C _ _

private theorem native_scalar_isBaseChange :
    IsBaseChange S
      ({ toRingHom := (nativePolynomialProjectiveScalarGradedMap σ R S).toRingHom
         commutes' := native_scalar_commutes σ R S } : P σ R →ₐ[R] P σ S).toLinearMap := by
  refine IsBaseChange.of_equiv (MvPolynomial.algebraTensorAlgEquiv (σ := σ) R S).toLinearEquiv ?_
  intro p
  change (MvPolynomial.algebraTensorAlgEquiv (σ := σ) R S) (1 ⊗ₜ[R] p) =
    MvPolynomial.map (σ := σ) (algebraMap R S) p
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]

theorem native_polynomial_projective_scalar_relevant :
    HomogeneousIdeal.irrelevant (G σ S) ≤ (HomogeneousIdeal.irrelevant (G σ R)).map
      (nativePolynomialProjectiveScalarGradedMap σ R S) :=
  HomogeneousIdeal.irrelevant_le_map_of_isBaseChange (G σ R)
    (nativePolynomialProjectiveScalarGradedMap σ R S)
    (native_scalar_commutes σ R S) (native_scalar_isBaseChange σ R S)

def nativePolynomialProjectiveScalarProjection : Proj (G σ S) ⟶ Proj (G σ R) :=
  Proj.map (nativePolynomialProjectiveScalarGradedMap σ R S)
    (native_polynomial_projective_scalar_relevant σ R S)

theorem actual_native_polynomial_projective_scalar_cartesian :
    IsPullback (nativePolynomialProjectiveScalarProjection σ R S)
      (Proj.toSpecCoeff (G σ S)) (Proj.toSpecCoeff (G σ R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  Proj.isPullback_map_of_isBaseChange (G σ R)
    (nativePolynomialProjectiveScalarGradedMap σ R S)
    (native_scalar_commutes σ R S) (native_scalar_isBaseChange σ R S)

theorem actual_native_polynomial_projective_scalar_preimage_coordinate (i : σ) :
    nativePolynomialProjectiveScalarProjection σ R S ⁻¹ᵁ
      Proj.basicOpen (G σ R) (MvPolynomial.X i) =
      Proj.basicOpen (G σ S) (MvPolynomial.X i) := by
  let f := nativePolynomialProjectiveScalarGradedMap σ R S
  have hX : f (MvPolynomial.X i) = MvPolynomial.X i := MvPolynomial.map_X _ _
  change Proj.map f _ ⁻¹ᵁ Proj.basicOpen (G σ R) (MvPolynomial.X i) = _
  exact (Proj.map_preimage_basicOpen f _ _).trans (congrArg (Proj.basicOpen (G σ S)) hX)

end
end EPI.ActualPolynomialProjectiveBaseChange
