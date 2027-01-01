import EPIPaperISexticOriginalCobleReesTotalSexticIdeal

/-! The original degree-zero sextic coefficient is exactly the same
polynomial used by the original E₀ marked Taylor and Hessian proofs,
in the same old plane coordinates and on the same actual Rees chart. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry BiranII
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.Fractions
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

private theorem originalOldCoordinateEvaluation_eq_dehom :
    coordinateEvaluation K = literalOriginalY0Dehom K := by
  apply MvPolynomial.ringHom_ext
  · intro x
    exact (MvPolynomial.eval₂Hom_C _ _ x).trans (MvPolynomial.eval₂Hom_C _ _ x).symm
  · intro i
    have h₁ : coordinateEvaluation K (MvPolynomial.X i) =
        Fin.cases (1 : Poly₂ K) (fun j : Fin 2 => MvPolynomial.X j) i :=
      MvPolynomial.eval₂Hom_X' _ _ i
    have h₂ : literalOriginalY0Dehom K (MvPolynomial.X i) = literalOriginalY0DehomCoords K i :=
      MvPolynomial.eval₂Hom_X' _ _ i
    have h₃ : Fin.cases (1 : Poly₂ K) (fun j : Fin 2 => MvPolynomial.X j) i =
        literalOriginalY0DehomCoords K i := by
      fin_cases i <;> rfl
    exact h₁.trans (h₃.trans h₂.symm)

theorem originalCoblePlaneChartSextic_dehomogenize :
    dehomogenize K (originalCoblePlaneChartSextic K 0) = literalOriginalY0Equation K := by
  let F := literalSexticImplicitEquation K
  have hF : F ∈ EPIPaperI.ActualPlaneChartZero.grade K 6 :=
    (MvPolynomial.mem_homogeneousSubmodule 6 F).2 (literalSexticImplicitEquation_homogeneous K)
  have hFrac : homogeneousFraction K 6 F hF = originalCoblePlaneChartSextic K 0 := rfl
  exact (congrArg (dehomogenize K) hFrac.symm).trans
    ((dehomogenize_homogeneousFraction K 6 F hF).trans
      (RingHom.congr_fun (originalOldCoordinateEvaluation_eq_dehom K) F))

variable [CharZero K] [IsAlgClosed K]

theorem originalCobleOldReesSexticPullback_eq_polynomial
    (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) :
    originalCobleOldReesSexticPullback K t =
      algebraMap (Poly₂ K) (OriginalCobleOldReesChartRing K t) (literalOriginalY0Equation K) :=
  congrArg (algebraMap (Poly₂ K) (OriginalCobleOldReesChartRing K t))
    (originalCoblePlaneChartSextic_dehomogenize K)

end EPIPaperISexticProj.E0AlgebraicSpecialization
