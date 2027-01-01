import EPIPaperISexticOriginalCobleOppositePolynomialDegree
import EPIPaperICobleWCanonicalGraphRowExpansion
import EPIPaperICobleWBranchGraphRowMarkedDivisibility
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Original §13.2 graph expansion, after the original opposite
weighted orders have been proved. On the critical strip u is nonnegative.
The bound h+2p=6ϖ+20u is the actual identity (13.1), and the twenty
factors are exactly P(−X), not independently chosen opposite roots. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open Polynomial EPIPaperI.CobleWBranchSeries
open scoped BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a (i : ActualE0BranchIndex) := originalCobleEulerAllBranchParameter K i
private abbrev P := originalCobleEulerAllBranchPolynomial K
private abbrev PNeg := (P K).comp (-Polynomial.X)

theorem original_Coble_opposite_marked_product :
    (∏ i : ActualE0BranchIndex, (Polynomial.X-Polynomial.C (-a K i))) = PNeg K := by
  apply Polynomial.funext
  intro x
  unfold PNeg P originalCobleEulerAllBranchPolynomial
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.eval_comp,Polynomial.eval_neg]
  have h : (∏ i : ActualE0BranchIndex, (x-(-a K i))) =
      ∏ i : ActualE0BranchIndex, -((-x)-a K i) := by
    apply Finset.prod_congr rfl
    intro i _
    ring
  rw [h,Finset.prod_neg]
  have hcard : (Finset.univ : Finset ActualE0BranchIndex).card = 20 := by decide
  rw [hcard,show (-1 : K)^20 = 1 by norm_num,one_mul]

theorem original_Coble_opposite_marked_product_natDegree :
    (PNeg K).natDegree = 20 := by
  rw [← original_Coble_opposite_marked_product K]
  rw [Polynomial.natDegree_prod (s := Finset.univ) (f := fun i : ActualE0BranchIndex =>
    Polynomial.X - Polynomial.C (-a K i)) (fun i _ => Polynomial.X_sub_C_ne_zero _)]
  simp only [Polynomial.natDegree_X_sub_C,Finset.sum_const,nsmul_eq_mul,mul_one]
  decide

private theorem opposite_parameters_injective :
    Function.Injective (fun i : ActualE0BranchIndex => -a K i) := by
  intro i j hij
  change -a K i = -a K j at hij
  have he : a K i = a K j := neg_inj.mp hij
  exact twenty_squares K (congrArg (fun z : K => z^2) he)

theorem original_Coble_opposite_graph_rows_divisible
    (p u : ℕ) (rows : Fin (p+1) → K[X])
    (hOrders : ∀ i : ActualE0BranchIndex, (branchParameter K)^u ∣
      branchSeriesMap K (-a K i) (originalGraphExpandedPolynomial K p rows))
    (j : Fin (p+1)) : (PNeg K)^(u-2*j.val) ∣ rows j := by
  classical
  let g (i : ActualE0BranchIndex) := Polynomial.X - Polynomial.C (-a K i)
  let e := u-2*j.val
  have hcop : Pairwise (fun i k : ActualE0BranchIndex => IsCoprime ((g i)^e) ((g k)^e)) := by
    intro i k hik
    have hne : (-a K i)-(-a K k) ≠ 0 := sub_ne_zero.mpr (fun he => hik (opposite_parameters_injective K he))
    have h : IsCoprime (g i) (g k) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr hne)
    exact h.pow
  have hLocal (i : ActualE0BranchIndex) : (g i)^e ∣ rows j :=
    branchGraphRows_dvd_at_actual_branch K (-a K i) p u rows (hOrders i) j
  have hD : (∏ i : ActualE0BranchIndex, (g i)^e) ∣ rows j :=
    Fintype.prod_dvd_of_coprime hcop hLocal
  have hProd : (∏ i : ActualE0BranchIndex, (g i)^e) = (PNeg K)^e := by
    rw [← original_Coble_opposite_marked_product K]
    exact Finset.prod_pow Finset.univ e g
  exact hProd ▸ hD

theorem original_Coble_opposite_graph_rows_factor_and_degree
    (h p u w : ℕ) (hNum : h+2*p = 6*w+20*u) (F : WChartRing K)
    (hP : F.natDegree ≤ p)
    (hCoe : ∀ k : ℕ, (F.coeff k).natDegree ≤ h)
    (hOrders : ∀ i : ActualE0BranchIndex,
      (branchParameter K)^u ∣ branchSeriesMap K (-a K i) F) :
    ∃ U : Fin (p+1) → K[X],
      (∀ j, originalCanonicalGraphRows K p F j = (PNeg K)^(u-2*j.val)*U j) ∧
      (∀ j, (U j).natDegree ≤ min (6*w+38*j.val) (h+2*(p-j.val))) ∧
      F = ∑ j : Fin (p+1), Polynomial.C ((PNeg K)^(u-2*j.val)*U j) *
        (Z K-(Y K)^2)^j.val := by
  let rows := originalCanonicalGraphRows K p F
  have hr : originalGraphExpandedPolynomial K p rows = F :=
    original_graph_canonical_rows_reconstruct K p F hP
  have hOrders' (i : ActualE0BranchIndex) : (branchParameter K)^u ∣
      branchSeriesMap K (-a K i) (originalGraphExpandedPolynomial K p rows) := by
    rw [hr]
    exact hOrders i
  have hDiv (j : Fin (p+1)) : (PNeg K)^(u-2*j.val) ∣ rows j :=
    original_Coble_opposite_graph_rows_divisible K p u rows hOrders' j
  let U : Fin (p+1) → K[X] := fun j => (hDiv j).choose
  have heq (j : Fin (p+1)) : rows j = (PNeg K)^(u-2*j.val)*U j :=
    (hDiv j).choose_spec
  have hn : (PNeg K).natDegree = 20 := original_Coble_opposite_marked_product_natDegree K
  have hz : PNeg K ≠ 0 := by
    intro h0
    rw [h0,Polynomial.natDegree_zero] at hn
    omega
  refine ⟨U,heq,?_,?_⟩
  · intro j
    have hBound : (rows j).natDegree ≤ h+2*(p-j.val) :=
      original_graph_canonical_row_degree_bound K h p F hP hCoe j
    by_cases hU : U j = 0
    · rw [hU,Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · rw [heq j,Polynomial.natDegree_mul (pow_ne_zero _ hz) hU,Polynomial.natDegree_pow,hn] at hBound
      have hj : j.val ≤ p := Nat.lt_succ_iff.mp j.isLt
      apply le_min
      · omega
      · omega
  · rw [← hr]
    unfold originalGraphExpandedPolynomial
    apply Finset.sum_congr rfl
    intro j _
    rw [heq j]

end EPIPaperISexticProj.E0AlgebraicSpecialization
