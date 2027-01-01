import EPIPaperISexticOriginalCobleDVREulerActualBranchDirectionalJet
import Mathlib.Algebra.Polynomial.Taylor

/-! The original affine normalization A chart sends its literal X/Z to
(a,1) in the actual branch dual numbers. Evaluating its actual polynomial
coordinate map therefore reads (p(a),p'(a)), not the image-curve coordinate. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj HomogeneousLocalization
open scoped Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

private theorem actualParamAtA_XZ_general {D : Type u} [CommRing D]
    (e : K →+* D) (s : D) (hs : IsUnit s) :
    paramAtA e hs (aChartT K) = s := by
  let φ := paramPolynomial e s
  have hz : IsUnit (φ (coordZ K)) := (param_Z e s).symm ▸ isUnit_one
  have hA : (paramAtA e hs).comp (zToA K) = Away.lift (grade K) φ hz :=
    Away.lift_comp_awayMap (𝒜 := grade K) φ (zOther_grade K) (A_factored K)
      (unitA e hs) hz
  have hx : coordX K ∈ grade K (1 • (1 : ℕ)) := by
    rw [one_nsmul]
    exact (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X K 0)
  have hRatio : zCoord K = Away.mk (grade K) (coordZ_grade K) 1 (coordX K) hx :=
    EPIPaperISexticChartNorm.awayXRatio_def (R := K) (1 : Fin 2) (0 : Fin 2)
  have hread : Away.lift (grade K) φ hz (zCoord K) = s := by
    have hm := away_ratio_mul (grade K) φ hz (coordZ_grade K) hx
    rw [← hRatio] at hm
    change Away.lift (grade K) φ hz (zCoord K) * paramPolynomial e s (coordZ K) =
      paramPolynomial e s (coordX K) at hm
    rw [param_Z,param_X,mul_one] at hm
    exact hm
  exact (RingHom.congr_fun hA (zCoord K)).trans hread

abbrev originalCobleAChartDualParameter (a : K) : TrivSqZeroExt K K := (a,1)
private theorem originalCobleAChartDualParameter_unit (a : K) (h : IsUnit a) :
    IsUnit (originalCobleAChartDualParameter K a) := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr h

def originalCobleAChartDualEvaluation (a : K) (ha : IsUnit a) : SrcA K →ₐ[K] TrivSqZeroExt K K where
  __ := paramAtA (algebraMap K (TrivSqZeroExt K K)) (originalCobleAChartDualParameter_unit K a ha)
  commutes' c := by
    let ε := originalCobleAChartDualParameter K a
    let f := algebraMap K (TrivSqZeroExt K K)
    change Away.lift (grade K) (paramPolynomial f ε)
      (unitA f (originalCobleAChartDualParameter_unit K a ha))
      (algebraMap (grade K 0) (SrcA K) (algebraMap K (grade K 0) c)) = f c
    rw [Away.lift_algebraMap,SetLike.GradeZero.coe_algebraMap]
    exact MvPolynomial.eval₂Hom_C _ _ _

theorem originalCobleAChartDualEvaluation_polynomial (a : K) (ha : IsUnit a) :
    (originalCobleAChartDualEvaluation K a ha).comp (actualAChartXZPolynomial K) =
      Polynomial.aeval (originalCobleAChartDualParameter K a) := by
  let f := originalCobleAChartDualEvaluation K a ha
  let ε := originalCobleAChartDualParameter K a
  apply Polynomial.algHom_ext
  change f (actualAChartXZPolynomial K Polynomial.X) = Polynomial.aeval ε Polynomial.X
  rw [actualAChartXZPolynomial_X,Polynomial.aeval_X]
  exact actualParamAtA_XZ_general K (algebraMap K (TrivSqZeroExt K K)) ε
    (originalCobleAChartDualParameter_unit K a ha)

private theorem originalCoble_dual_poly_derivative (a : K) (p : K[X]) :
    Polynomial.aeval (originalCobleAChartDualParameter K a) p =
      (p.eval a,p.derivative.eval a) := by
  let A : TrivSqZeroExt K K := TrivSqZeroExt.inl a
  let ε : TrivSqZeroExt K K := TrivSqZeroExt.inr 1
  have he : ε^2 = 0 := (pow_two ε).trans (TrivSqZeroExt.inr_mul_inr K (1 : K) (1 : K))
  have eqA : A = TrivSqZeroExt.inlAlgHom K K K a := rfl
  have hparam : originalCobleAChartDualParameter K a = A+ε :=
    TrivSqZeroExt.ext (by change a = a + 0; rw [add_zero])
      (by change (1 : K) = 0+1; rw [zero_add])
  let e : K →ₐ[K] TrivSqZeroExt K K := TrivSqZeroExt.inlAlgHom K K K
  have hEval (q : K[X]) :
      Polynomial.aeval A q = (TrivSqZeroExt.inl (q.eval a) : TrivSqZeroExt K K) :=
    (congrArg (fun x : TrivSqZeroExt K K => Polynomial.aeval x q) eqA).trans
      (Polynomial.aeval_algHom_apply e a q)
  have hTaylor :
      Polynomial.aeval (originalCobleAChartDualParameter K a) p =
        Polynomial.aeval A p + Polynomial.aeval A p.derivative * ε :=
    (congrArg (fun x : TrivSqZeroExt K K => Polynomial.aeval x p) hparam).trans
      (Polynomial.aeval_add_of_sq_eq_zero p A ε he)
  have hm :
      Polynomial.aeval A p.derivative * ε =
        (TrivSqZeroExt.inr (p.derivative.eval a • (1 : K)) : TrivSqZeroExt K K) :=
    (congrArg (fun x : TrivSqZeroExt K K => x * ε) (hEval p.derivative)).trans
      (TrivSqZeroExt.inl_mul_inr (p.derivative.eval a) (1 : K))
  refine hTaylor.trans ((congrArg₂ (· + ·) (hEval p) hm).trans ?_)
  exact TrivSqZeroExt.ext (by change p.eval a + 0 = p.eval a; rw [add_zero])
    (by change (0 : K) + p.derivative.eval a * 1 = p.derivative.eval a; rw [zero_add,mul_one])

theorem originalCobleAChartDualEvaluation_polynomial_coefficients (a : K) (ha : IsUnit a)
    (p : K[X]) : originalCobleAChartDualEvaluation K a ha (actualAChartXZPolynomial K p) =
      (p.eval a,p.derivative.eval a) :=
  (DFunLike.congr_fun (originalCobleAChartDualEvaluation_polynomial K a ha) p).trans
    (originalCoble_dual_poly_derivative K a p)

theorem originalCobleAChartDualEvaluation_actual_image (a : K) (ha : IsUnit a)
    (x : AffineImageRing K) :
    originalCobleAChartDualEvaluation K a ha (actualImageFactorRing K x) =
      actualAffineImageParamJet K a ha x := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
