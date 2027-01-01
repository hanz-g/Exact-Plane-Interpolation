import EPIPaperICobleWBranchGraphRows
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.BigOperators
import Lean.Elab.Tactic.Omega

/-! Canonical graph rows of the actual bounded W polynomial. Translation
in the outer variable by the literal y² gives an exact decomposition
with the precise degree widening 2(q−j), not a choice of row vector. -/
noncomputable section
namespace EPIPaperI.CobleWBranchSeries
open scoped BigOperators Polynomial
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]

def originalCanonicalGraphRows (q : ℕ) (P : WChartRing K) : Fin (q+1) → K[X] :=
  fun j => (Polynomial.taylor ((Polynomial.X : K[X])^2) P).coeff j.val

theorem original_graph_canonical_rows_reconstruct (q : ℕ) (P : WChartRing K)
    (hP : P.natDegree ≤ q) :
    originalGraphExpandedPolynomial K q (originalCanonicalGraphRows K q P) = P := by
  let r : K[X] := Polynomial.X^2
  have hG : Z K - (Y K)^2 = Polynomial.X - Polynomial.C r := by
    change Polynomial.X - (Polynomial.C (Polynomial.X : K[X]))^2 =
      Polynomial.X - Polynomial.C ((Polynomial.X : K[X])^2)
    rw [map_pow]
  apply Polynomial.taylor_injective r
  rw [originalGraphExpandedPolynomial,map_sum]
  simp only [hG,Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.taylor_pow,Polynomial.taylor_X_sub_C,
    originalCanonicalGraphRows]
  change (∑ j : Fin (q+1), Polynomial.C ((Polynomial.taylor r P).coeff j.val) * Polynomial.X^j.val) =
    Polynomial.taylor r P
  exact (Fin.sum_univ_eq_sum_range
    (fun j : ℕ => Polynomial.C ((Polynomial.taylor r P).coeff j) * Polynomial.X^j) (q+1)).trans
      (Polynomial.as_sum_range_C_mul_X_pow' (Polynomial.taylor r P)
        (by rw [Polynomial.natDegree_taylor]; omega : (Polynomial.taylor r P).natDegree < q+1)).symm

theorem original_graph_canonical_row_eq_sum (q : ℕ) (P : WChartRing K)
    (hP : P.natDegree ≤ q) (j : Fin (q+1)) :
    originalCanonicalGraphRows K q P j =
      ∑ k ∈ Finset.range (q+1),
        P.coeff k * (((Polynomial.X : K[X])^2)^(k-j.val) * (k.choose j.val : K[X])) := by
  let r : K[X] := Polynomial.X^2
  have hExp := Polynomial.as_sum_range_C_mul_X_pow' P (by omega : P.natDegree < q+1)
  have hT : Polynomial.taylor r P =
      ∑ k ∈ Finset.range (q+1), Polynomial.C (P.coeff k) * (Polynomial.X + Polynomial.C r)^k := by
    calc
      _ = Polynomial.taylor r (∑ k ∈ Finset.range (q+1), Polynomial.C (P.coeff k) * Polynomial.X^k) :=
        congrArg (Polynomial.taylor r) hExp
      _ = _ := by simp only [map_sum,Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.taylor_X_pow]
  change (Polynomial.taylor r P).coeff j.val = _
  rw [hT, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_add_C_pow]

theorem original_graph_canonical_row_degree_bound (h q : ℕ) (P : WChartRing K)
    (hP : P.natDegree ≤ q)
    (hCoe : ∀ k : ℕ, (P.coeff k).natDegree ≤ h) (j : Fin (q+1)) :
    (originalCanonicalGraphRows K q P j).natDegree ≤ h+2*(q-j.val) := by
  rw [original_graph_canonical_row_eq_sum K q P hP j]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  have hkq : k ≤ q := by have := Finset.mem_range.mp hk; omega
  have hX : (((Polynomial.X : K[X])^2)^(k-j.val) * (k.choose j.val : K[X])).natDegree ≤ 2*(k-j.val) := by
    refine Polynomial.natDegree_mul_le.trans ?_
    simp only [Polynomial.natDegree_pow,Polynomial.natDegree_X,Polynomial.natDegree_natCast,mul_one,add_zero]
    omega
  exact Polynomial.natDegree_mul_le.trans
    ((add_le_add (hCoe k) hX).trans (by omega))

end EPIPaperI.CobleWBranchSeries
