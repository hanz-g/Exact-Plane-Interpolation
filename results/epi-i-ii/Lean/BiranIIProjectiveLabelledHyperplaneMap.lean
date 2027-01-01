import BiranIIPolynomialDeletePivot
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-! The polynomial Proj hyperplane obtained by deleting exactly the
label a. Later a := none is the actual original τ direction. -/
namespace BiranII.ProjectiveLabelledHyperplaneMap
open AlgebraicGeometry CategoryTheory MvPolynomial
open BiranII.PolynomialDeletePivot
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type v} {k : Type (max u v)} [CommRing k] (a : σ)
local notation "P" => (MvPolynomial σ k)
local notation "D" => (MvPolynomial {b : σ // b ≠ a} k)
local notation "G" => (MvPolynomial.homogeneousSubmodule σ k)
local notation "H" => (MvPolynomial.homogeneousSubmodule {b : σ // b ≠ a} k)

private def hyperplaneLabelValue : σ → D :=
  open Classical in
  fun j => if h : j = a then 0 else MvPolynomial.X ⟨j, h⟩

private theorem hyperplane_label_value_degree_one (j : σ) :
    hyperplaneLabelValue (k := k) a j ∈ H 1 := by
  classical
  by_cases h : j = a
  · simp [hyperplaneLabelValue, h]
  · simpa only [hyperplaneLabelValue, dite_eq_right h] using
      (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X k (⟨j, h⟩ : {b : σ // b ≠ a}))

private theorem hyperplane_delete_preserves_degree (n : ℕ) (p : P) (hp : p ∈ G n) :
    polynomialDeletePivot (k := k) a p ∈ H n := by
  have hh : p.IsWeightedHomogeneous (fun _ : σ => (1 : ℕ)) n := by
    simpa only [nsmul_eq_mul, mul_one, Nat.cast_id] using
      ((mem_homogeneousSubmodule _ _).mp hp).isWeightedHomogeneous_const (1 : ℕ)
  have hw : (MvPolynomial.aeval (hyperplaneLabelValue (k := k) a)) p ∈ H n :=
    hh.aeval_mem (hyperplane_label_value_degree_one a)
  exact hw

def projectiveLabelledHyperplaneGraded : G →+*ᵍ H where
  toRingHom := (polynomialDeletePivot (k := k) a).toRingHom
  map_mem := fun {n p} hp => hyperplane_delete_preserves_degree a n p hp

theorem projective_labelled_hyperplane_X_forget (j : {b : σ // b ≠ a}) :
    projectiveLabelledHyperplaneGraded (k := k) a (MvPolynomial.X j.val) = MvPolynomial.X j :=
  polynomialDeletePivot_X a j

theorem projective_labelled_hyperplane_X_zero :
    projectiveLabelledHyperplaneGraded (k := k) a (MvPolynomial.X a) = 0 := by
  change polynomialDeletePivot (k := k) a (MvPolynomial.X a) = 0
  simp [polynomialDeletePivot]

theorem projective_labelled_hyperplane_irrelevant :
    HomogeneousIdeal.irrelevant H ≤
      (HomogeneousIdeal.irrelevant G).map (projectiveLabelledHyperplaneGraded (k := k) a) := by
  change (HomogeneousIdeal.irrelevant H).toIdeal ≤
    Ideal.map (projectiveLabelledHyperplaneGraded (k := k) a).toRingHom
      (HomogeneousIdeal.irrelevant G).toIdeal
  rw [MvPolynomial.irrelevant_eq_span_X]
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨b, rfl⟩
  have hb : (MvPolynomial.X b.val : P) ∈ (HomogeneousIdeal.irrelevant G).toIdeal :=
    HomogeneousIdeal.mem_irrelevant_of_mem G Nat.one_pos
      ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X k b.val))
  have hh := Ideal.mem_map_of_mem (projectiveLabelledHyperplaneGraded (k := k) a).toRingHom hb
  change projectiveLabelledHyperplaneGraded (k := k) a (MvPolynomial.X b.val) ∈ _ at hh
  rwa [projective_labelled_hyperplane_X_forget] at hh

def projectiveLabelledHyperplane : Proj H ⟶ Proj G :=
  Proj.map (projectiveLabelledHyperplaneGraded (k := k) a)
    (projective_labelled_hyperplane_irrelevant (k := k) a)

theorem projective_labelled_hyperplane_preimage_X_forget (b : {b : σ // b ≠ a}) :
    (projectiveLabelledHyperplane (k := k) a) ⁻¹ᵁ (Proj.basicOpen G (MvPolynomial.X b.val)) =
      Proj.basicOpen H (MvPolynomial.X b) := by
  rw [projectiveLabelledHyperplane, Proj.map_preimage_basicOpen, projective_labelled_hyperplane_X_forget]

theorem projective_labelled_hyperplane_preimage_X_zero :
    (projectiveLabelledHyperplane (k := k) a) ⁻¹ᵁ (Proj.basicOpen G (MvPolynomial.X a)) = ⊥ := by
  rw [projectiveLabelledHyperplane, Proj.map_preimage_basicOpen, projective_labelled_hyperplane_X_zero,
    Proj.basicOpen_zero]

end
end BiranII.ProjectiveLabelledHyperplaneMap
