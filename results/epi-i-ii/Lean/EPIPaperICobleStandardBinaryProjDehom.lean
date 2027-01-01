import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! The literal dehomogenization arrow on the given binary polynomial Proj
chart. Only the forward arrow and its readbacks are proved here. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry HomogeneousLocalization
open scoped AlgebraicGeometry Polynomial

universe u
variable (D : Type u) [CommRing D]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev standardBinaryProj : Scheme :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin 2) D)

abbrev standardBinaryChartRing (i : Fin 2) :=
  Away (MvPolynomial.homogeneousSubmodule (Fin 2) D)
    (MvPolynomial.X i : MvPolynomial (Fin 2) D)

abbrev standardBinaryDehomCoordinates (i : Fin 2) (j : Fin 2) : D[X] :=
  if j = i then 1 else Polynomial.X

def standardBinaryDehomEval (i : Fin 2) : MvPolynomial (Fin 2) D →+* D[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (standardBinaryDehomCoordinates D i)

theorem standardBinaryDehomEval_self (i : Fin 2) :
    standardBinaryDehomEval D i (MvPolynomial.X i) = 1 :=
  (MvPolynomial.eval₂Hom_X' Polynomial.C (standardBinaryDehomCoordinates D i) i).trans
    (ite_eq_left rfl)

def standardBinaryDehom (i : Fin 2) : standardBinaryChartRing D i →+* D[X] :=
  Away.lift (MvPolynomial.homogeneousSubmodule (Fin 2) D) (standardBinaryDehomEval D i)
    (standardBinaryDehomEval_self D i ▸ isUnit_one)

def standardBinaryNormalize (i : Fin 2) : MvPolynomial (Fin 2) D →ₐ[D] standardBinaryChartRing D i :=
  MvPolynomial.aeval (R := D) (TauCeti.MvPolynomial.awayXRatio (R := D) i)

theorem standardBinaryDehom_comp_normalize (i : Fin 2) :
    (standardBinaryDehom D i).comp (standardBinaryNormalize D i).toRingHom =
      standardBinaryDehomEval D i :=
  RingHom.lift_comp_aeval_awayXRatio (standardBinaryDehomEval D i) i
    (standardBinaryDehomEval_self D i)

theorem standardBinaryDehom_coeff (i : Fin 2) (z : D) :
    standardBinaryDehom D i (algebraMap D (standardBinaryChartRing D i) z) = Polynomial.C z := by
  have hz := RingHom.congr_fun (standardBinaryDehom_comp_normalize D i) (MvPolynomial.C z)
  let n : Fin 2 → standardBinaryChartRing D i := TauCeti.MvPolynomial.awayXRatio (R := D) i
  change standardBinaryDehom D i (MvPolynomial.aeval n (MvPolynomial.C z)) =
    standardBinaryDehomEval D i (MvPolynomial.C z) at hz
  exact (congrArg (standardBinaryDehom D i) (MvPolynomial.aeval_C (f := n) z)).symm.trans
    (hz.trans (MvPolynomial.eval₂Hom_C Polynomial.C (standardBinaryDehomCoordinates D i) z))

theorem standardBinaryDehom_rev (i : Fin 2) :
    standardBinaryDehom D i (TauCeti.MvPolynomial.awayXRatio (R := D) i i.rev) =
      Polynomial.X := by
  have hne : i.rev ≠ i := by fin_cases i <;> decide
  let n : Fin 2 → standardBinaryChartRing D i := TauCeti.MvPolynomial.awayXRatio (R := D) i
  have hz := RingHom.congr_fun (standardBinaryDehom_comp_normalize D i) (MvPolynomial.X i.rev)
  change standardBinaryDehom D i (MvPolynomial.aeval n (MvPolynomial.X i.rev)) =
    standardBinaryDehomEval D i (MvPolynomial.X i.rev) at hz
  exact (congrArg (standardBinaryDehom D i) (MvPolynomial.aeval_X (R := D) n i.rev)).symm.trans
    (hz.trans ((MvPolynomial.eval₂Hom_X' Polynomial.C (standardBinaryDehomCoordinates D i)
      i.rev).trans (ite_eq_right hne)))

end EPIPaperI.CobleSecondBlowupChart
