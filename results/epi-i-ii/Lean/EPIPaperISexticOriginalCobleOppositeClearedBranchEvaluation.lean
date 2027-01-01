import EPIPaperISexticOriginalCobleOppositeBranchPolynomialEval
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open Polynomial EPIPaperI.CobleWBranchSeries EPI.CobleOppositeRuling
open EPI.CobleBivariatePolynomialCoefficientTable
open scoped BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a (i : ActualE0BranchIndex) := originalCobleEulerAllBranchParameter K i

private theorem original_actual_branch_eval_clearing_factor
    (i : ActualE0BranchIndex) (n : ℕ) (H : (K[X])[X]) :
    originalCobleBranchTransposedEval K i (Polynomial.C ((originalCobleOppositeP2 K)^n)*H) =
      ((originalCobleOppositeP2 K).eval₂ (pointConst K) (branchZ K (a K i)))^n *
        originalCobleBranchTransposedEval K i H := by
  let E := originalCobleBranchTransposedEval K i
  have hC : E (Polynomial.C ((originalCobleOppositeP2 K)^n)) =
      ((originalCobleOppositeP2 K)^n).eval₂ (pointConst K) (branchZ K (a K i)) :=
    Polynomial.eval₂_C _ _
  exact (map_mul E _ H).trans (congrArg (· * E H) (hC.trans (Polynomial.eval₂_pow (p := originalCobleOppositeP2 K) _ _ n)))

theorem original_Coble_actual_13_5_cleared_branch_identity_signed
    (i : ActualE0BranchIndex) (F G : WChartRing K) (h q p : ℕ) (u₀ : ℤ)
    (hFq : F.natDegree ≤ q) (hFh : ∀ k, (F.coeff k).natDegree ≤ h)
    (hTransform : originalCobleOppositeFractionTransform K h u₀
      (originalCobleWPolynomialBinaryForm K G h p) = originalCobleWPolynomialBinaryForm K F h q) :
    ((originalCobleOppositeP2 K).eval₂ (pointConst K) (branchZ K (a K i)))^u₀.toNat*
        branchSeriesMap K (a K i) F =
      ((originalCobleOppositeP2 K).eval₂ (pointConst K) (branchZ K (a K i)))^(-u₀).toNat *
      (∑ j : Fin (h+1),
        (bivariateBaseCoefficient K G p j.val).eval₂ (pointConst K) (branchZ K (a K i))*
          (originalCobleOppositeBranchS0 K i)^(h-j.val)*(originalCobleOppositeBranchS1 K i)^j.val) := by
  let E : (K[X])[X] →+* BranchSeries K := originalCobleBranchTransposedEval K i
  let U := originalCobleWTransposedPolynomial K F h q
  let V := originalCobleOppositeForwardNumerator K G h p
  let A := ((originalCobleOppositeP2 K).eval₂ (pointConst K) (branchZ K (a K i)))^u₀.toNat
  let B := ((originalCobleOppositeP2 K).eval₂ (pointConst K) (branchZ K (a K i)))^(-u₀).toNat
  have hp : E (Polynomial.C ((originalCobleOppositeP2 K)^u₀.toNat)*U) =
      E (Polynomial.C ((originalCobleOppositeP2 K)^(-u₀).toNat)*V) :=
    congrArg E (original_Coble_opposite_forward_cleared_polynomial_signed K F G h q p u₀ hTransform)
  have hU : E (Polynomial.C ((originalCobleOppositeP2 K)^u₀.toNat)*U) = A*E U :=
    original_actual_branch_eval_clearing_factor K i u₀.toNat U
  have hV : E (Polynomial.C ((originalCobleOppositeP2 K)^(-u₀).toNat)*V) = B*E V :=
    original_actual_branch_eval_clearing_factor K i (-u₀).toNat V
  have he : A*E U = B*E V := hU.symm.trans (hp.trans hV)
  exact (congrArg (A * ·) (original_Coble_branch_transposed_eval_eq K i F h q hFq hFh)).symm.trans
    (he.trans (congrArg (B * ·) (original_Coble_branch_forward_eval_eq K i G h p)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
