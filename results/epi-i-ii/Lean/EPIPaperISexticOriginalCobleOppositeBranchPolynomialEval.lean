import EPIPaperISexticOriginalCobleOppositeForwardClearedSignedPolynomial
import EPIPaperISexticOriginalCobleOppositeLeadingBranchSeries

/-! Evaluate the literal determinant-cleared (13.5) polynomial identity
on the very same twenty branches y=a+w,z=(a+w)²+ϑw². This derives the
cleared formal-series input of the actual leading matching theorem. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open Polynomial EPIPaperI.CobleWBranchSeries EPI.CobleOppositeRuling
open EPI.CobleBivariatePolynomialCoefficientTable
open scoped BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a (i : ActualE0BranchIndex) := originalCobleEulerAllBranchParameter K i

def originalCobleBranchTransposedEval (i : ActualE0BranchIndex) : (K[X])[X] →+* BranchSeries K :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (pointConst K) (branchZ K (a K i))) (branchY K (a K i))

private theorem eval_top_y_index_rev (h : ℕ) (j : Fin (h+1)) :
    (Fin.revPerm j).val = h-j.val := by
  rw [Fin.revPerm_apply,Fin.val_rev]
  omega

theorem original_Coble_branch_transposed_eval_eq
    (i : ActualE0BranchIndex) (F : WChartRing K) (h q : ℕ)
    (hFq : F.natDegree ≤ q) (hFh : ∀ k, (F.coeff k).natDegree ≤ h) :
    originalCobleBranchTransposedEval K i (originalCobleWTransposedPolynomial K F h q) =
      branchSeriesMap K (a K i) F := by
  let x := a K i
  let y := branchY K x
  let z := branchZ K x
  let E := originalCobleBranchTransposedEval K i
  let f (j : Fin (h+1)) := (bivariateBaseCoefficient K F q j.val).eval₂ (pointConst K) z*y^j.val
  have hC (g : K[X]) : E (Polynomial.C g) = g.eval₂ (pointConst K) z := Polynomial.eval₂_C _ _
  have hX : E Polynomial.X = y := Polynomial.eval₂_X _ _
  have hEval : branchSeriesMap K x F = ∑ j : Fin (h+1), f j := by
    change F.eval₂ (Polynomial.eval₂RingHom (pointConst K) y) z = _
    rw [bivariate_eval₂_same_coefficient_table K F h q hFq hFh]
    exact (Fin.sum_univ_eq_sum_range
      (fun j : ℕ => (bivariateBaseCoefficient K F q j).eval₂ (pointConst K) z*y^j) (h+1)).symm
  change E (originalCobleWTransposedPolynomial K F h q) = _
  unfold originalCobleWTransposedPolynomial
  rw [map_sum]
  simp only [map_mul,map_pow,hC,hX]
  rw [hEval]
  calc
    _ = ∑ j : Fin (h+1), f (Fin.revPerm j) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold f
      rw [eval_top_y_index_rev]
    _ = _ := Equiv.sum_comp Fin.revPerm f

theorem original_Coble_branch_forward_eval_eq
    (i : ActualE0BranchIndex) (G : WChartRing K) (h p : ℕ) :
    originalCobleBranchTransposedEval K i (originalCobleOppositeForwardNumerator K G h p) =
      ∑ j : Fin (h+1),
        (bivariateBaseCoefficient K G p j.val).eval₂ (pointConst K) (branchZ K (a K i))*
          (originalCobleOppositeBranchS0 K i)^(h-j.val)*(originalCobleOppositeBranchS1 K i)^j.val := by
  let x := a K i
  let y := branchY K x
  let z := branchZ K x
  let E := originalCobleBranchTransposedEval K i
  have hC (g : K[X]) : E (Polynomial.C g) = g.eval₂ (pointConst K) z := Polynomial.eval₂_C _ _
  have hX : E Polynomial.X = y := Polynomial.eval₂_X _ _
  have h₀ : E (originalCobleOppositeForwardS0 K) = originalCobleOppositeBranchS0 K i := by
    unfold originalCobleOppositeForwardS0 originalCobleOppositeBranchS0
    rw [map_add,map_mul,hC,hC,hX]
    rw [mul_comm ((originalCobleOppositeOdd K).eval₂ (pointConst K) z) y]
  have h₁ : E (originalCobleOppositeForwardS1 K) = originalCobleOppositeBranchS1 K i := by
    let A := originalCobleOppositeEven K
    let B := originalCobleOppositeOdd K
    have hL : E (Polynomial.C (Polynomial.X*B)) = z*B.eval₂ (pointConst K) z := by
      have h' : (Polynomial.X*B).eval₂ (pointConst K) z =
          z*B.eval₂ (pointConst K) z :=
        (Polynomial.eval₂_mul (pointConst K) z).trans
          (congrArg (fun r : BranchSeries K => r*B.eval₂ (pointConst K) z) (Polynomial.eval₂_X _ _))
      exact (hC (Polynomial.X*B)).trans h'
    have hR : E (Polynomial.C A*Polynomial.X) = y*A.eval₂ (pointConst K) z :=
      (map_mul E (Polynomial.C A) Polynomial.X).trans
        ((congrArg₂ (· * ·) (hC A) hX).trans (mul_comm _ _))
    change E (Polynomial.C (Polynomial.X*B)+Polynomial.C A*Polynomial.X) = _
    exact (map_add E _ _).trans (congrArg₂ (· + ·) hL hR)
  change E (originalCobleOppositeForwardNumerator K G h p) = _
  unfold originalCobleOppositeForwardNumerator
  rw [map_sum]
  simp only [map_mul,map_pow,hC,h₀,h₁]
  let f (j : Fin (h+1)) := (bivariateBaseCoefficient K G p j.val).eval₂ (pointConst K) z*
    (originalCobleOppositeBranchS0 K i)^(h-j.val)*(originalCobleOppositeBranchS1 K i)^j.val
  calc
    _ = ∑ j : Fin (h+1), f (Fin.revPerm j) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold f
      rw [eval_top_y_index_rev]
      have hj : j.val ≤ h := Nat.lt_succ_iff.mp j.isLt
      rw [show h-(h-j.val) = j.val by omega]
    _ = _ := Equiv.sum_comp Fin.revPerm f

end EPIPaperISexticProj.E0AlgebraicSpecialization
