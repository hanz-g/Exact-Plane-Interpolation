import EPIPaperISexticOriginalCobleOriginalCubicSquareOnOldGammaExceptionalUnion

/-! For the same actual chosen cubic, the coefficient at the original
marked node equals its literal normalization numerator divided by
the actual A-coordinate cubed. This is not a choice of a new cubic. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj Polynomial
open scoped BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a (b : Bool) (i : Fin 10) := originalCobleEulerAllBranchParameter K (b,originalCobleFinTenOrder i)
private abbrev H (b : Bool) (i : Fin 10) := paramPolynomial (RingHom.id K) (a K b i) (formA K)

theorem original_coble_actual_chosen_cubic_node_value_normalized
    (i : Fin 10) (b : Bool) (c : planeGrade K 3) (κ : K)
    (hc : originalCobleCubicDehomPullback K c =
      Polynomial.C κ * originalCobleCubicOtherBranchProduct K (originalCobleFinTenOrder i)) :
    originalCobleCubicAtNode K (originalCobleFinTenOrder i) c.val =
      κ * (originalCobleCubicOtherBranchProduct K (originalCobleFinTenOrder i)).eval (a K b i) / (H K b i)^3 := by
  let x := a K b i
  have hx : x≠0 := EPI.Roster.model.branch_nonzero (EPI.Roster.embed K) (EPI.Roster.embed_injective K)
    (b,originalCobleFinTenOrder i)
  have hH : H K b i=x^2 := param_A _ _
  have h := original_cubic_evaluate_same_original_branch K c (b,originalCobleFinTenOrder i)
  rw [hc,Polynomial.eval_mul,Polynomial.eval_C] at h
  rw [hH,←pow_mul]
  change originalCobleCubicAtNode K (originalCobleFinTenOrder i) c.val =
    κ* (originalCobleCubicOtherBranchProduct K (originalCobleFinTenOrder i)).eval x / x^6
  exact (eq_div_iff (pow_ne_zero 6 hx)).mpr ((mul_comm _ _).trans h.symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
