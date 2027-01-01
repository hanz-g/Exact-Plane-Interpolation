import EPIPaperIActualPlaneFixedDegreeSection

/-! The exact degree-normalized homogenization used by the original section
map is K-linear, even though its written formula uses totalDegree. Equality
is checked only in the fixed homogeneous degree and in the very same chart. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalFixedHomogenizationLinear

open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneFixedDegreeSection

universe u
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem evaluation_smul (a : K) (P : Poly₃ K) :
    coordinateEvaluation K (a • P) = a • coordinateEvaluation K P := by
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, coordinateEvaluation,
    MvPolynomial.eval₂Hom_C]

private theorem boundedDegree {D : ℕ} (p : MvPolynomial.restrictTotalDegree (Fin 2) K D) :
    (p : Poly₂ K).totalDegree ≤ D := by
  have h := p.property
  rw [MvPolynomial.mem_restrictTotalDegree] at h
  exact h

/-- The same existing fixedHomogenization, with no dependence on the chosen
degree proof and including zero and D = 0. -/
noncomputable def originalFixedHomogenizationLinear (D : ℕ) :
    MvPolynomial.restrictTotalDegree (Fin 2) K D →ₗ[K] grade K D where
  toFun p := ⟨fixedHomogenization K D p, fixedHomogenization_mem K D p (boundedDegree K p)⟩
  map_add' p q := by
    apply Subtype.ext
    exact homogeneous_eq_of_same_original_coefficient K D _ _
      (fixedHomogenization_mem K D (p + q) (boundedDegree K (p + q)))
      ((grade K D).add_mem
        (fixedHomogenization_mem K D p (boundedDegree K p))
        (fixedHomogenization_mem K D q (boundedDegree K q))) (by
        change coordinateEvaluation K
          (fixedHomogenization K D ((p : Poly₂ K) + (q : Poly₂ K))) =
          coordinateEvaluation K (fixedHomogenization K D p + fixedHomogenization K D q)
        rw [evaluate_fixedHomogenization, map_add, evaluate_fixedHomogenization,
          evaluate_fixedHomogenization])
  map_smul' a p := by
    apply Subtype.ext
    exact homogeneous_eq_of_same_original_coefficient K D _ _
      (fixedHomogenization_mem K D (a • p) (boundedDegree K (a • p)))
      ((grade K D).smul_mem a (fixedHomogenization_mem K D p (boundedDegree K p))) (by
        change coordinateEvaluation K (fixedHomogenization K D (a • (p : Poly₂ K))) =
          coordinateEvaluation K (a • fixedHomogenization K D p)
        rw [evaluate_fixedHomogenization, evaluation_smul, evaluate_fixedHomogenization])

theorem originalFixedHomogenizationLinear_apply (D : ℕ)
    (p : MvPolynomial.restrictTotalDegree (Fin 2) K D) :
    ((originalFixedHomogenizationLinear K D p : grade K D) : Poly₃ K) =
      fixedHomogenization K D p := rfl

end EPIPaperI.OriginalFixedHomogenizationLinear
