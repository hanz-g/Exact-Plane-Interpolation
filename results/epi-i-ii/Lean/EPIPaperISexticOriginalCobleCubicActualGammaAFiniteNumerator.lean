import EPIPaperISexticOriginalCobleCubicNativeNormalizationCoefficient
import EPICobleOriginalBinaryDehomogeneousDegree

/-! Remove the temporary homogeneous localization from the cubic equation.
The numerator and the unit denominator are both now literal functions
in the genuine finite normalization ring SrcA of the old sextic. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj HomogeneousLocalization EPI.CobleOriginalBinaryDehomogeneousDegree
open scoped Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K]

abbrev originalCobleCubicActualFiniteAdenominator : SrcA K :=
  actualAChartXZPolynomial K (dehom K (formA K))

private theorem native_actualA_XZ_to_function_field (x : Polynomial K) :
    literalRatPointSource K (actualAChartXZPolynomial K x) = algebraMap (Polynomial K) (RatFunc K) x := by
  change literalRatPointSource K (zToA K (zPoly K x)) = _
  exact (RingHom.congr_fun (literalRatPointSource_comp_z K) (zPoly K x)).trans
    (DFunLike.congr_fun (ratZ_comp_zPoly K) x)

private theorem same_binary_finite_evaluation :
    (algebraMap (Polynomial K) (RatFunc K)).comp (dehom K) =
      paramPolynomial (algebraMap K (RatFunc K)) (RatFunc.X : RatFunc K) := by
  let ψ := paramPolynomial (algebraMap K (RatFunc K)) (RatFunc.X : RatFunc K)
  let a := algebraMap (Polynomial K) (RatFunc K)
  apply MvPolynomial.ringHom_ext
  · intro c
    have hc : dehom K (MvPolynomial.C c) = Polynomial.C c := MvPolynomial.eval₂Hom_C _ _ _
    change a (dehom K (MvPolynomial.C c)) = ψ (MvPolynomial.C c)
    calc
      _ = a (Polynomial.C c) := congrArg a hc
      _ = algebraMap K (RatFunc K) c := (RatFunc.algebraMap_C c).trans
        (RingHom.congr_fun (RatFunc.algebraMap_eq_C (K := K)) c).symm
      _ = _ := (MvPolynomial.eval₂Hom_C _ _ _).symm
  · intro j
    fin_cases j
    · change a (dehom K (coordX K)) = ψ (coordX K)
      exact (congrArg a (param_X _ _)).trans (RatFunc.algebraMap_X.trans (param_X _ _).symm)
    · change a (dehom K (coordZ K)) = ψ (coordZ K)
      exact (congrArg a (param_Z _ _)).trans ((map_one a).trans (param_Z _ _).symm)

theorem original_coble_cubic_finite_Adenominator_unit :
    IsUnit (originalCobleCubicActualFiniteAdenominator K) := by
  have h : dehom K (formA K) = (Polynomial.X : Polynomial K)^2 := param_A _ _
  have hA : originalCobleCubicActualFiniteAdenominator K = (aChartT K)^2 :=
    (congrArg (actualAChartXZPolynomial K) h).trans
      ((map_pow (actualAChartXZPolynomial K) _ _).trans
        (congrArg (fun z : SrcA K => z^2) (actualAChartXZPolynomial_X K)))
  exact hA.symm ▸ (IsUnit.of_mul_eq_one (aChartTInv K) (aChartT_mul_inv K)).pow 2

theorem original_coble_cubic_exact_finite_A_numerator (p : planeGrade K 3) :
    originalCobleAffineNormalizationFromPlane K (originalCobleCubicOnOldAffinePlane K p) *
      (originalCobleCubicActualFiniteAdenominator K)^3 =
      actualAChartXZPolynomial K (dehom K (literalSexticSubstitution K p.val)) := by
  let f := literalRatPointSource K
  let ψ := paramPolynomial (algebraMap K (RatFunc K)) (RatFunc.X : RatFunc K)
  let hψ : IsUnit (ψ (formA K)) := unitA _ (isUnit_iff_ne_zero.mpr RatFunc.X_ne_zero)
  let v : OrdA K →+* RatFunc K := IsLocalization.Away.lift (formA K) hψ
  have hRead (b : Poly K) :
      f (actualAChartXZPolynomial K (dehom K b)) = ψ b :=
    (native_actualA_XZ_to_function_field K _).trans (RingHom.congr_fun (same_binary_finite_evaluation K) b)
  have hLoc (b : Poly K) : v (algebraMap (Poly K) (OrdA K) b) = ψ b :=
    RingHom.congr_fun (IsLocalization.Away.lift_comp (formA K) hψ) b
  apply literalRatPointSource_injective K
  have h0 := congrArg v (originalCobleCubicAffineNormalization_clear K p)
  rw [map_mul,map_pow] at h0
  rw [map_mul,map_pow]
  change _ * (f (actualAChartXZPolynomial K (dehom K (formA K))))^3 = _
  rw [hRead (formA K),hRead (literalSexticSubstitution K p.val)]
  rw [hLoc (formA K),hLoc (literalSexticSubstitution K p.val)] at h0
  exact h0

end EPIPaperISexticProj.E0AlgebraicSpecialization
