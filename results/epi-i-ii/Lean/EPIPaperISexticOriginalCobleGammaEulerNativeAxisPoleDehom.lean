import EPIPaperISexticOriginalCobleGammaEulerAxisDenominators
import EPIPaperICobleStandardBinaryProjDehom

/-! Native finite and reciprocal coordinate values of the very same three
degree-one marked poles. These are taken in the actual homogeneous
localizations of the original binary normalization, not a chosen A¹. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry HomogeneousLocalization
open scoped Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
private theorem gammaSourceBinary_dehom_homogeneous (k : Fin 2) (n : ℕ)
    (p : Poly K) (hp : p ∈ grade K n) :
    standardBinaryDehom K k (Away.mk (grade K)
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K k))
      n p (by simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using hp)) =
        standardBinaryDehomEval K k p := by
  have h := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hp).aeval_awayXRatio k
  have hL := RingHom.congr_fun (standardBinaryDehom_comp_normalize K k) p
  exact (congrArg (standardBinaryDehom K k) h).symm.trans hL

abbrev originalCobleGammaEulerNativePoleRatio (k : Fin 2) (i : Fin 3) :
    standardBinaryChartRing K k :=
  Away.mk (grade K)
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K k))
    1 (originalCobleGammaEulerPoleForm K i)
    (by simpa only [one_nsmul] using originalCobleGammaEulerPoleForm_homogeneous K i)

omit [CharZero K] [IsAlgClosed K] in
private theorem gammaSourceBinary_dehom_linear (k : Fin 2) (a : K) :
    standardBinaryDehomEval K k (coordX K-MvPolynomial.C a*coordZ K) =
      standardBinaryDehomCoordinates K k 0-Polynomial.C a*standardBinaryDehomCoordinates K k 1 := by
  let f := standardBinaryDehomEval K k
  let x := standardBinaryDehomCoordinates K k
  calc
    _ = f (coordX K)-f (MvPolynomial.C a*coordZ K) := map_sub f _ _
    _ = f (coordX K)-f (MvPolynomial.C a)*f (coordZ K) :=
      congrArg (fun z : K[X] => f (coordX K)-z) (map_mul f _ _)
    _ = x 0-Polynomial.C a*x 1 :=
      congrArg₂ (fun z w : K[X] => z-w)
        (MvPolynomial.eval₂Hom_X' Polynomial.C x 0)
        (congrArg₂ (fun z w : K[X] => z*w)
          (MvPolynomial.eval₂Hom_C Polynomial.C x a) (MvPolynomial.eval₂Hom_X' Polynomial.C x 1))

theorem originalCobleGammaEulerNativePoleRatio_finite (i : Fin 3) :
    standardBinaryDehom K 1 (originalCobleGammaEulerNativePoleRatio K 1 i) =
      Polynomial.X-Polynomial.C (originalCobleEulerPoleParameter K i) := by
  have h := gammaSourceBinary_dehom_homogeneous K 1 1 (originalCobleGammaEulerPoleForm K i)
    (originalCobleGammaEulerPoleForm_homogeneous K i)
  exact h.trans ((gammaSourceBinary_dehom_linear K 1 (originalCobleEulerPoleParameter K i)).trans
    (by
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have hx : standardBinaryDehomCoordinates K 1 0 = (Polynomial.X : K[X]) := ite_eq_right h01
      have hy : standardBinaryDehomCoordinates K 1 1 = (1 : K[X]) := ite_eq_left (show (1 : Fin 2)=1 from rfl)
      rw [hx,hy,mul_one]))

theorem originalCobleGammaEulerNativePoleRatio_infinite (i : Fin 3) :
    standardBinaryDehom K 0 (originalCobleGammaEulerNativePoleRatio K 0 i) =
      1-Polynomial.C (originalCobleEulerPoleParameter K i)*Polynomial.X := by
  have h := gammaSourceBinary_dehom_homogeneous K 0 1 (originalCobleGammaEulerPoleForm K i)
    (originalCobleGammaEulerPoleForm_homogeneous K i)
  exact h.trans ((gammaSourceBinary_dehom_linear K 0 (originalCobleEulerPoleParameter K i)).trans
    (by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have hx : standardBinaryDehomCoordinates K 0 0 = (1 : K[X]) := ite_eq_left (show (0 : Fin 2)=0 from rfl)
      have hy : standardBinaryDehomCoordinates K 0 1 = (Polynomial.X : K[X]) := ite_eq_right h10
      rw [hx,hy]))

end EPIPaperISexticProj.E0AlgebraicSpecialization
