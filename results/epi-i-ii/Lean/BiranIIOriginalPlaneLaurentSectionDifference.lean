import BiranIIOriginalPlaneLaurentSectionReadback

/-! Signed differences of the actual original weighted sections are sent
to the identical finite Laurent differences. This follows from the native
twisting-sheaf fraction subtraction, not equality of pointwise sets. -/
namespace BiranII.OriginalPlaneLaurentSectionDifference
open AlgebraicGeometry CategoryTheory Opposite MvPolynomial
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIPaperI.CriticalProjectiveGlobalSectionOverlap
open EPIPaperI.CriticalOriginalProjectiveProductFractionCharts
open BiranII.PlaneLaurentFractionCode BiranII.OriginalPlaneLaurentSectionReadback
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

private theorem code_sub {k : Type u} [CommRing k] (m : Fin 3 →₀ ℕ)
    (F G : MvPolynomial (Fin 3) k) :
    planeFractionLaurent m (F - G) = planeFractionLaurent m F - planeFractionLaurent m G :=
  map_sub (Finsupp.embDomain.addMonoidHom (planeFractionExponent m))
    (AddMonoidAlgebra.coeff F) (AddMonoidAlgebra.coeff G)

variable (k : Type u) [CommRing k]

theorem actual_original_laurent_readback_preserves_difference
    {d : ℕ} (C : OriginalMonomialChart k d) {D : ℤ}
    (s t : Γ(Proj.twistingSheaf (planeGrading k) D, productOpen k C.v)) :
    actualOriginalLaurentSection k C (s - t) =
      actualOriginalLaurentSection k C s - actualOriginalLaurentSection k C t := by
  let p := chosenOriginalFraction k C D s
  let q := chosenOriginalFraction k C D t
  let N := p.N + q.N
  let n := q.N * d + p.n
  have hn : (n : ℤ) = (N*d : ℕ) + D := by
    have hp := p.degree_eq
    change ((q.N * d + p.n : ℕ) : ℤ) = ((p.N+q.N)*d : ℕ) + D
    rw [Nat.add_mul]
    push_cast at *
    omega
  have hComm : (q.N * d) + p.n = p.N * d + q.n := by
    have hp := p.degree_eq
    have hq := q.degree_eq
    push_cast at hp hq
    omega
  have hp' : C.v.val ^ q.N * p.numerator.val ∈ planeGrading k n :=
    SetLike.mul_mem_graded (denominator_pow_mem k C.v q.N) p.numerator.property
  have hq' : C.v.val ^ p.N * q.numerator.val ∈ planeGrading k n := by
    change C.v.val ^ p.N * q.numerator.val ∈ planeGrading k (q.N*d+p.n)
    rw [hComm]
    exact SetLike.mul_mem_graded (denominator_pow_mem k C.v p.N) q.numerator.property
  let F : planeGrading k n := ⟨_, sub_mem hp' hq'⟩
  have hForm : s - t = productFraction k C.v hn F := by
    have hsub := Proj.twistingSheaf.const_sub_const p.degree_eq q.degree_eq
      p.numerator.property (denominator_pow_mem k C.v p.N)
      q.numerator.property (denominator_pow_mem k C.v q.N)
      (product_open_le_power k C.v p.N) (product_open_le_power k C.v q.N)
    calc
      s - t = productFraction k C.v p.degree_eq p.numerator -
          productFraction k C.v q.degree_eq q.numerator :=
        congrArg₂ (· - ·) p.eq_repr q.eq_repr
      _ = _ := hsub.trans (Proj.twistingSheaf.const_ext (by
        change C.v.val ^ N * F.val = (C.v.val ^ p.N * C.v.val ^ q.N) * F.val
        rw [show N = p.N + q.N from rfl, pow_add]))
  calc
    _ = planeFractionLaurent (N • C.exponent) F.val :=
      actual_original_laurent_section_is_any_fraction_code k C (s - t) hn F hForm
    _ = planeFractionLaurent (p.N • C.exponent) p.numerator.val -
        planeFractionLaurent (q.N • C.exponent) q.numerator.val := by
      change planeFractionLaurent ((p.N+q.N) • C.exponent)
        (C.v.val^q.N * p.numerator.val - C.v.val^p.N * q.numerator.val) = _
      rw [C.power_eq q.N, C.power_eq p.N, add_nsmul, code_sub,
        plane_fraction_laurent_raise_both]
      rw [add_comm (p.N • C.exponent) (q.N • C.exponent), plane_fraction_laurent_raise_both]
    _ = _ := rfl

end
end BiranII.OriginalPlaneLaurentSectionDifference
