import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

/-! Dehomogenization in the actual degree-zero coordinate ring of the original
plane's chart (D_+(X_0)). The two affine variables are in the original order. -/
open HomogeneousLocalization

namespace EPIPaperI.ActualPlaneChartZero

noncomputable section

universe u
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Poly₃ := MvPolynomial (Fin 3) K
abbrev Poly₂ := MvPolynomial (Fin 2) K
abbrev grade := MvPolynomial.homogeneousSubmodule (Fin 3) K

abbrev chartRing :=
  Away (grade K) (MvPolynomial.X (0 : Fin 3) : Poly₃ K)

/-- Evaluation of the original polynomial variables at (1,x,y), in that order. -/
def coordinateEvaluation : Poly₃ K →+* Poly₂ K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Fin.cases (1 : Poly₂ K) (fun i : Fin 2 => MvPolynomial.X i))

private theorem coordinateEvaluation_X_zero :
    coordinateEvaluation K (MvPolynomial.X (0 : Fin 3)) = 1 := by
  simp only [coordinateEvaluation, MvPolynomial.eval₂Hom_X', Fin.cases_zero]

private theorem denominatorUnit :
    IsUnit (coordinateEvaluation K (MvPolynomial.X (0 : Fin 3))) :=
  (coordinateEvaluation_X_zero K).symm ▸ isUnit_one

private theorem denominatorUnit_eq_one :
    (denominatorUnit K).unit = (1 : (Poly₂ K)ˣ) := by
  apply Units.ext
  exact (IsUnit.unit_spec (denominatorUnit K)).trans (coordinateEvaluation_X_zero K)

private theorem coordinate_mem (i : Fin 3) :
    (MvPolynomial.X i : Poly₃ K) ∈ grade K (1 : ℕ) :=
  (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X K i)

private theorem coordinate_mem_once (i : Fin 3) :
    (MvPolynomial.X i : Poly₃ K) ∈ grade K (1 • (1 : ℕ)) := by
  simpa only [one_nsmul] using coordinate_mem K i

/-- The actual chart ring map: restrict the homogeneous localization lift at (X_0). -/
def dehomogenize : chartRing K →+* Poly₂ K :=
  Away.lift (grade K) (coordinateEvaluation K) (denominatorUnit K)

/-- The genuine element (X_{i+1}/X_0) of the original degree-zero chart ring. -/
def coordinateRatio (i : Fin 2) : chartRing K :=
  Away.mk (grade K) (coordinate_mem K 0) 1
    (MvPolynomial.X i.succ) (coordinate_mem_once K i.succ)

theorem dehomogenize_coordinateRatio (i : Fin 2) :
    dehomogenize K (coordinateRatio K i) = MvPolynomial.X i := by
  have h : dehomogenize K (coordinateRatio K i) =
      coordinateEvaluation K (MvPolynomial.X i.succ) *
        (↑(((denominatorUnit K).unit ^ (1 : ℕ))⁻¹) : Poly₂ K) :=
    Away.lift_mk (𝒜 := grade K) (coordinateEvaluation K) (denominatorUnit K)
      (coordinate_mem K 0) 1 (MvPolynomial.X i.succ) (coordinate_mem_once K i.succ)
  have hEval : coordinateEvaluation K (MvPolynomial.X i.succ) = MvPolynomial.X i := by
    simp only [coordinateEvaluation, MvPolynomial.eval₂Hom_X', Fin.cases_succ]
  have hUnit : (((denominatorUnit K).unit ^ (1 : ℕ))⁻¹ : (Poly₂ K)ˣ) = 1 :=
    (congrArg (fun t : (Poly₂ K)ˣ => t⁻¹)
      ((pow_one (denominatorUnit K).unit).trans (denominatorUnit_eq_one K))).trans inv_one
  have hScalar : (↑(((denominatorUnit K).unit ^ (1 : ℕ))⁻¹) : Poly₂ K) = 1 :=
    (congrArg (fun t : (Poly₂ K)ˣ => (t : Poly₂ K)) hUnit).trans Units.val_one
  have hProduct : coordinateEvaluation K (MvPolynomial.X i.succ) *
      (↑(((denominatorUnit K).unit ^ (1 : ℕ))⁻¹) : Poly₂ K) = MvPolynomial.X i * 1 :=
    congrArg₂ (fun a b : Poly₂ K => a * b) hEval hScalar
  exact h.trans (hProduct.trans (mul_one _))

end
end EPIPaperI.ActualPlaneChartZero
