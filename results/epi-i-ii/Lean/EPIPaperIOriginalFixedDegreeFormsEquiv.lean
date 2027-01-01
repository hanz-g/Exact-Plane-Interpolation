import EPIPaperIOriginalFixedHomogenizationLinear
import EPIPaperIOriginalFixedDegreeDehomReadback

/-! Genuine fixed-degree forms in the original P² coordinates. The two
directions are exactly the existing degree-D homogenization and evaluation
at (1, u, v), not an arbitrary vector-space equivalence. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalFixedDegreeFormsEquiv

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneFixedDegreeSection
open EPIPaperI.OriginalFixedHomogenizationLinear EPIPaperI.OriginalFixedDegreeDehomReadback

universe u
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

private theorem fixedHomogenization_bijective (D : ℕ) :
    Function.Bijective (originalFixedHomogenizationLinear K D) := by
  constructor
  · intro P Q h
    have he := congrArg (fun F : grade K D => coordinateEvaluation K F.val) h
    change coordinateEvaluation K (fixedHomogenization K D P.val) =
      coordinateEvaluation K (fixedHomogenization K D Q.val) at he
    exact Subtype.ext ((evaluate_fixedHomogenization K D P.val).symm.trans
      (he.trans (evaluate_fixedHomogenization K D Q.val)))
  · intro F
    let P : Poly₂ K := coordinateEvaluation K F.val
    have hP : P.totalDegree ≤ D :=
      (original_dehom_totalDegree_le K F.val).trans
        (((MvPolynomial.mem_homogeneousSubmodule D F.val).1 F.property).totalDegree_le)
    let Q : MvPolynomial.restrictTotalDegree (Fin 2) K D :=
      ⟨P, by rw [MvPolynomial.mem_restrictTotalDegree]; exact hP⟩
    refine ⟨Q, Subtype.ext ?_⟩
    change fixedHomogenization K D P = F.val
    exact homogeneous_eq_of_same_original_coefficient K D _ _
      (fixedHomogenization_mem K D P hP) F.property (evaluate_fixedHomogenization K D P)

def originalFixedDegreeFormsEquiv (D : ℕ) :
    MvPolynomial.restrictTotalDegree (Fin 2) K D ≃ₗ[K] grade K D :=
  LinearEquiv.ofBijective (originalFixedHomogenizationLinear K D)
    (fixedHomogenization_bijective K D)

theorem originalFixedDegreeFormsEquiv_apply (D : ℕ)
    (P : MvPolynomial.restrictTotalDegree (Fin 2) K D) :
    (originalFixedDegreeFormsEquiv K D P).val = fixedHomogenization K D P.val :=
  originalFixedHomogenizationLinear_apply K D P

theorem originalFixedDegreeFormsEquiv_symm_apply (D : ℕ) (F : grade K D) :
    ((originalFixedDegreeFormsEquiv K D).symm F).val = coordinateEvaluation K F.val := by
  let E := originalFixedDegreeFormsEquiv K D
  have h := congrArg (fun G : grade K D => coordinateEvaluation K G.val) (E.apply_symm_apply F)
  change coordinateEvaluation K (fixedHomogenization K D (E.symm F).val) =
    coordinateEvaluation K F.val at h
  exact (evaluate_fixedHomogenization K D (E.symm F).val).symm.trans h

end
end EPIPaperI.OriginalFixedDegreeFormsEquiv
