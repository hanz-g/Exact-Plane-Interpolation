import EPI.DirectionsTaylor

/-! Identify every entry of the differential chart with the Hasse
coefficient in precisely the order used by the actual plane matrix. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap EPI.Plane
namespace Taylor
variable [CharZero K] (p w : K × K)

variable {d n : ℕ} (x : Lower K d)

omit [CharZero K] in
theorem as_sum :
    Plane.sections K d x =
      ∑ i : Fin d, ∑ j : Fin (i.val+1), x i j • (xMinus 0 ^ j.val * yMinus 0 ^ j.rev.val) := by
  apply Subtype.ext
  funext z
  change affineEvaluation z (Plane.sections K d x) = affineEvaluation z _
  have a : affineEvaluation z (xMinus 0) = z.1 := sub_zero _
  have b : affineEvaluation z (yMinus 0) = z.2 := sub_zero _
  simp only [sections_eval,planeValue,homValue,map_sum,map_smul,map_mul,map_pow,a,b,
    smul_eq_mul,mul_assoc]

theorem hasse (i : Fin n) :
    chartSymbol (frame K) affineEvaluation (Plane.sections K d) p i.val x =
      truncatedJet p n d x i := by
  rw [chartSymbol,comp_apply,as_sum]
  simp only [map_sum,map_smul,monomial,truncatedJet,LinearMap.sum_apply,Finset.sum_apply,
    comp_apply,proj_apply,layerJet,pi_apply]
  rfl

theorem layer (j : ℕ) :
    chartSymbol (frame K) affineEvaluation (Plane.sections K d) p j x =
      layerCoeff K j (shift p (polynomial K d x)) := by
  have r := hasse p x (Fin.last j)
  refine r.trans ?_
  funext i
  exact (coefficient_jet p x (Fin.last j) i).symm

theorem leading (j : ℕ) :
    form K j (chartSymbol (frame K) affineEvaluation (Plane.sections K d) p j x) =
      top j (shift p (polynomial K d x)) := by
  rw [layer,← layerCoeff_top,form_of_coeff (homogeneousComponent_mem ..)]

end Taylor

end
end EPI.Quartet
