import EPIPaperIActualPlaneFixedDegreeSection

/-! The native homogeneous form provided by the actual projective H⁰ map
returns the bounded affine polynomial used by the original atSites. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry BigOperators

namespace EPIPaperI.OriginalFixedDegreeDehomReadback

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneFixedDegreeSection

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def coordinateForDegree (K : Type u) [Field K] : Fin 3 → Poly₂ K :=
  Fin.cases 1 (fun i : Fin 2 => MvPolynomial.X i)

private theorem literal_coordinate_degree_le_one
    (K : Type u) [Field K] (j : Fin 3) : (coordinateForDegree K j).totalDegree ≤ 1 := by
  refine Fin.cases (motive := fun k : Fin 3 => (coordinateForDegree K k).totalDegree ≤ 1)
    ?_ (fun i => ?_) j
  · change (1 : Poly₂ K).totalDegree ≤ 1
    simpa only [MvPolynomial.totalDegree_one] using (Nat.zero_le 1)
  · change (MvPolynomial.X i : Poly₂ K).totalDegree ≤ 1
    rw [MvPolynomial.totalDegree_X]

theorem original_dehom_totalDegree_le
    (K : Type u) [Field K] (F : Poly₃ K) :
    (coordinateEvaluation K F).totalDegree ≤ F.totalDegree := by
  let g : Fin 3 → Poly₂ K := Fin.cases 1 (fun i : Fin 2 => MvPolynomial.X i)
  have hf : coordinateEvaluation K F =
      ∑ m ∈ F.support, coordinateEvaluation K (MvPolynomial.monomial m (F.coeff m)) :=
    (congrArg (coordinateEvaluation K) F.as_sum).trans
      (map_sum (coordinateEvaluation K) (fun m => MvPolynomial.monomial m (F.coeff m)) F.support)
  rw [hf]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  have he : coordinateEvaluation K (MvPolynomial.monomial m (F.coeff m)) =
      MvPolynomial.C (F.coeff m) * ∏ j ∈ m.support, g j ^ m j :=
    MvPolynomial.eval₂Hom_monomial MvPolynomial.C g m (F.coeff m)
  rw [he]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hPow (j : Fin 3) : (g j ^ m j).totalDegree ≤ m j :=
    (MvPolynomial.totalDegree_pow (g j) (m j)).trans
      ((Nat.mul_le_mul_left (m j) (literal_coordinate_degree_le_one K j)).trans_eq (mul_one _))
  have hProd :
      (∏ j ∈ m.support, g j ^ m j).totalDegree ≤ ∑ j ∈ m.support, m j :=
    (MvPolynomial.totalDegree_finsetProd m.support (fun j => g j ^ m j)).trans
      (Finset.sum_le_sum fun j _ => hPow j)
  exact hProd.trans (MvPolynomial.le_totalDegree hm)

theorem original_native_homogeneous_section_has_bounded_coefficient
    (K : Type u) [Field K] (D : ℕ) (F : grade K D) :
    ∃ (P : Poly₂ K) (hP : P.totalDegree ≤ D),
      P = coordinateEvaluation K F.val ∧
      sectionFromBounded K D P hP = Proj.toTwistingSheaf (grade K)
        (rfl : (D : ℤ) = (D : ℤ)) (⊤ : (originalPlane K).Opens) F := by
  let P := coordinateEvaluation K F.val
  have hP : P.totalDegree ≤ D :=
    (original_dehom_totalDegree_le K F.val).trans
      (((MvPolynomial.mem_homogeneousSubmodule D F.val).1 F.property).totalDegree_le)
  refine ⟨P, hP, rfl, ?_⟩
  have hForm : fixedHomogenization K D P = F.val :=
    homogeneous_eq_of_same_original_coefficient K D _ _ (fixedHomogenization_mem K D P hP)
      F.property (evaluate_fixedHomogenization K D P)
  change Proj.toTwistingSheaf (grade K) (rfl : (D : ℤ) = (D : ℤ)) ⊤
      (⟨fixedHomogenization K D P, fixedHomogenization_mem K D P hP⟩ : grade K D) = _
  exact congrArg (Proj.toTwistingSheaf (grade K) (rfl : (D : ℤ) = (D : ℤ))
    (⊤ : (originalPlane K).Opens)) (Subtype.ext hForm)

end EPIPaperI.OriginalFixedDegreeDehomReadback
