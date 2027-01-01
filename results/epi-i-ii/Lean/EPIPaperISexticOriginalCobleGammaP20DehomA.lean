import EPIPaperISexticOriginalCobleActualGammaBinaryAxisUnits

/-! The literal homogeneous P20, dehomogenized at Z and carried
along the actual homogeneous-localization transition zToA,
is the already proved old marked generator on the original A chart. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj HomogeneousLocalization
open scoped Polynomial BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

def originalCobleGammaP20_Z_degreeZero : SrcZ K :=
  Away.mk (grade K) (coordZ_grade K) 20 (originalCobleGammaBranchPolynomialHomogeneous K)
    (by simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using
      originalCobleGammaBranchPolynomialHomogeneous_grade K)

theorem originalCobleGammaP20_dehom_on_Z :
    zEval K (originalCobleGammaP20_Z_degreeZero K) = originalCobleEulerAllBranchPolynomial K := by
  let E := zEvalPolynomial K
  let H := originalCobleGammaBranchPolynomialHomogeneous K
  have hZ : E (coordZ K) = 1 := zEvalPolynomial_denom K
  have hX : E (coordX K) = (Polynomial.X : K[X]) :=
    MvPolynomial.aeval_X (paramCoords (Polynomial.X : K[X])) (0 : Fin 2)
  have hC (x : K) : E (MvPolynomial.C x) = Polynomial.C x := E.commutes x
  have hUnit : IsUnit (E (coordZ K)) := hZ.symm ▸ isUnit_one
  have hU : hUnit.unit = 1 := Units.ext (hUnit.unit_spec.trans hZ)
  have hLift : zEval K (originalCobleGammaP20_Z_degreeZero K) =
      E H * (↑((hUnit.unit ^ 20)⁻¹) : K[X]) :=
    Away.lift_mk (𝒜 := grade K) E.toRingHom hUnit (coordZ_grade K) 20 H (by
      simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using
        originalCobleGammaBranchPolynomialHomogeneous_grade K)
  rw [hLift,hU]
  simp only [one_pow,inv_one,Units.val_one,mul_one,
    H,originalCobleGammaBranchPolynomialHomogeneous,originalCobleEulerAllBranchPolynomial,
    map_prod,map_sub,map_mul,hX,hC,hZ]

theorem originalCobleGammaP20_dehom_readback_on_A :
    zToA K (originalCobleGammaP20_Z_degreeZero K) =
      actualAChartXZPolynomial K (originalCobleEulerAllBranchPolynomial K) := by
  obtain ⟨q,hq⟩ := zPoly_surjective K (originalCobleGammaP20_Z_degreeZero K)
  have hInv : zEval K (zPoly K q) = q := DFunLike.congr_fun (zEval_zPoly K) q
  have hqP : q = originalCobleEulerAllBranchPolynomial K :=
    hInv.symm.trans ((congrArg (zEval K) hq).trans (originalCobleGammaP20_dehom_on_Z K))
  exact congrArg (zToA K) (hq.symm.trans (congrArg (zPoly K) hqP))

end EPIPaperISexticProj.E0AlgebraicSpecialization
