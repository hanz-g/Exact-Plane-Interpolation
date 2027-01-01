import EPIPaperIActualPlaneChartZeroDehomogenize

/-! The reverse map into the original degree-zero standard chart, and the
identity on the affine polynomial ring in this direction only. -/
open HomogeneousLocalization

namespace EPIPaperI.ActualPlaneChartZero.Reverse

noncomputable section
universe u
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Send the two affine variables to the actual original ratios X₁/X₀ and X₂/X₀. -/
def toChart : Poly₂ K →+* chartRing K :=
  MvPolynomial.eval₂Hom (algebraMap K (chartRing K)) (coordinateRatio K)

theorem toChart_X (i : Fin 2) :
    toChart K (MvPolynomial.X i) = coordinateRatio K i :=
  MvPolynomial.eval₂Hom_X' _ _ i

theorem toChart_C (a : K) :
    toChart K (MvPolynomial.C a) = algebraMap K (chartRing K) a :=
  MvPolynomial.eval₂Hom_C _ _ a

private theorem dehomogenize_coeff (a : K) :
    dehomogenize K (algebraMap K (chartRing K) a) = MvPolynomial.C a := by
  let a₀ : grade K 0 := algebraMap K (grade K 0) a
  have ha₀ : (a₀ : Poly₃ K) = MvPolynomial.C a := by
    change (↑(algebraMap K (grade K 0) a) : Poly₃ K) = algebraMap K (Poly₃ K) a
    exact SetLike.GradeZero.coe_algebraMap (grade K) a
  have hden₀ : coordinateEvaluation K (MvPolynomial.X (0 : Fin 3)) = 1 := by
    simp only [coordinateEvaluation, MvPolynomial.eval₂Hom_X', Fin.cases_zero]
  let hden : IsUnit (coordinateEvaluation K (MvPolynomial.X (0 : Fin 3))) :=
    hden₀.symm ▸ isUnit_one
  have hLift :
      dehomogenize K (algebraMap K (chartRing K) a) = coordinateEvaluation K a₀ :=
    Away.lift_algebraMap (𝒜 := grade K) (coordinateEvaluation K) hden a₀
  have hEval : coordinateEvaluation K (MvPolynomial.C a : Poly₃ K) =
      (MvPolynomial.C a : Poly₂ K) :=
    MvPolynomial.eval₂Hom_C _ _ a
  exact hLift.trans ((congrArg (fun t : Poly₃ K => coordinateEvaluation K t) ha₀).trans hEval)

/-- Substituting in the genuine chart ratios and then dehomogenizing recovers
the original affine polynomial. No inverse identity on all chart fractions yet. -/
theorem dehomogenize_comp_toChart :
    (dehomogenize K).comp (toChart K) = RingHom.id (Poly₂ K) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change dehomogenize K (toChart K (MvPolynomial.C a)) = MvPolynomial.C a
    exact (congrArg (fun t : chartRing K => dehomogenize K t) (toChart_C K a)).trans
      (dehomogenize_coeff K a)
  · intro i
    change dehomogenize K (toChart K (MvPolynomial.X i)) = MvPolynomial.X i
    exact (congrArg (fun t : chartRing K => dehomogenize K t) (toChart_X K i)).trans
      (dehomogenize_coordinateRatio K i)

end
end EPIPaperI.ActualPlaneChartZero.Reverse
