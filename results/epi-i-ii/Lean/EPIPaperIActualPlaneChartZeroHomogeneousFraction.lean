import EPIPaperIActualPlaneChartZeroDehomogenize

/-! Readback of a degree-d numerator over X₀ᵈ in the original degree-zero
chart ring. This does not identify the full chart with affine space. -/
open HomogeneousLocalization

namespace EPIPaperI.ActualPlaneChartZero.Fractions

noncomputable section
universe u
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem x0_mem :
    (MvPolynomial.X (0 : Fin 3) : Poly₃ K) ∈ grade K (1 : ℕ) :=
  (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X K 0)

private theorem mem_nsmul_one (d : ℕ) (F : Poly₃ K) (hF : F ∈ grade K d) :
    F ∈ grade K (d • (1 : ℕ)) := by
  simpa only [Nat.nsmul_eq_mul, mul_one] using hF

/-- The indicated original homogeneous fraction F / X₀ᵈ, even when d is zero. -/
def homogeneousFraction (d : ℕ) (F : Poly₃ K) (hF : F ∈ grade K d) : chartRing K :=
  Away.mk (grade K) (x0_mem K) d F (mem_nsmul_one K d F hF)

theorem dehomogenize_homogeneousFraction (d : ℕ)
    (F : Poly₃ K) (hF : F ∈ grade K d) :
    dehomogenize K (homogeneousFraction K d F hF) = coordinateEvaluation K F := by
  have hzero : coordinateEvaluation K (MvPolynomial.X (0 : Fin 3)) = 1 := by
    simp only [coordinateEvaluation, MvPolynomial.eval₂Hom_X', Fin.cases_zero]
  let hden : IsUnit (coordinateEvaluation K (MvPolynomial.X (0 : Fin 3))) :=
    hzero.symm ▸ isUnit_one
  have hu : hden.unit = (1 : (Poly₂ K)ˣ) := by
    apply Units.ext
    exact (IsUnit.unit_spec hden).trans hzero
  have hfraction : dehomogenize K (homogeneousFraction K d F hF) =
      coordinateEvaluation K F * (↑((hden.unit ^ d)⁻¹) : Poly₂ K) :=
    Away.lift_mk (𝒜 := grade K) (coordinateEvaluation K) hden (x0_mem K)
      d F (mem_nsmul_one K d F hF)
  have hPow : hden.unit ^ d = (1 : (Poly₂ K)ˣ) :=
    (congrArg (fun t : (Poly₂ K)ˣ => t ^ d) hu).trans (one_pow d)
  have hInv : ((hden.unit ^ d)⁻¹ : (Poly₂ K)ˣ) = 1 :=
    (congrArg (fun t : (Poly₂ K)ˣ => t⁻¹) hPow).trans inv_one
  have hScalar : (↑((hden.unit ^ d)⁻¹) : Poly₂ K) = 1 :=
    (congrArg (fun t : (Poly₂ K)ˣ => (t : Poly₂ K)) hInv).trans Units.val_one
  have hProduct : coordinateEvaluation K F * (↑((hden.unit ^ d)⁻¹) : Poly₂ K) =
      coordinateEvaluation K F * 1 :=
    congrArg (fun t : Poly₂ K => coordinateEvaluation K F * t) hScalar
  exact hfraction.trans (hProduct.trans (mul_one _))

end
end EPIPaperI.ActualPlaneChartZero.Fractions
