import EPIPaperISexticOriginalCobleCubicExactEighteenContacts

/-! The same cubic and its same exact eighteen marked linear factors.
On Γ_A one can cancel the actual radius using Q_i C = c·P20, while on
the actual omitted E_i its affine value is a nonzero scalar. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open scoped BigOperators
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev a := originalCobleEulerAllBranchParameter K

def originalCobleCubicSelectedPairFactor (i : ActualE0PairIndex) : Polynomial K :=
  (Polynomial.X - Polynomial.C (a K (false,i))) *
    (Polynomial.X - Polynomial.C (a K (true,i)))

theorem originalCobleP20_split_same_pair_and_other_eighteen (i : ActualE0PairIndex) :
    originalCobleEulerAllBranchPolynomial K =
      originalCobleCubicSelectedPairFactor K i * originalCobleCubicOtherBranchProduct K i := by
  classical
  let S : Finset ActualE0BranchIndex := {(false,i),(true,i)}
  let D := originalCobleCubicOtherBranches i
  let f := fun x : ActualE0BranchIndex => Polynomial.X - Polynomial.C (a K x)
  have hS (j : ActualE0BranchIndex) : j ∈ S ↔ j.2=i := by
    rcases j with ⟨b,j⟩
    cases b <;> simp [S]
  have hU : S ∪ D = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    exact Finset.mem_union.mpr ((em (j.2=i)).imp ((hS j).mpr) ((EPIPaperISexticProj.E0AlgebraicSpecialization.otherBranches_iff i j).mpr))
  have hDis : Disjoint S D :=
    Finset.disjoint_left.mpr (fun j hj hk => ((EPIPaperISexticProj.E0AlgebraicSpecialization.otherBranches_iff i j).mp hk) ((hS j).mp hj))
  have hProd : (∏ j ∈ S, f j) = originalCobleCubicSelectedPairFactor K i := by
    have hn : (false,i) ∉ ({(true,i)} : Finset ActualE0BranchIndex) := by simp
    change (∏ j ∈ insert (false,i) ({(true,i)} : Finset ActualE0BranchIndex), f j) = _
    rw [Finset.prod_insert hn,Finset.prod_singleton]
    rfl
  change (∏ j : ActualE0BranchIndex, f j) = originalCobleCubicSelectedPairFactor K i * ∏ j ∈ D, f j
  exact (congrArg (fun V : Finset ActualE0BranchIndex => ∏ j ∈ V, f j) hU.symm).trans
    ((Finset.prod_union hDis).trans
      (congrArg (fun x : Polynomial K => x * ∏ j ∈ D, f j) hProd))

theorem original_same_cubic_pair_factor_cancels_to_P20
    (i : ActualE0PairIndex) (p : planeGrade K 3) (c : K)
    (h : originalCobleCubicDehomPullback K p =
      Polynomial.C c * originalCobleCubicOtherBranchProduct K i) :
    originalCobleCubicSelectedPairFactor K i * originalCobleCubicDehomPullback K p =
      Polynomial.C c * originalCobleEulerAllBranchPolynomial K := by
  rw [h, originalCobleP20_split_same_pair_and_other_eighteen]
  ring

theorem original_same_exact_cubic_has_nonzero_omitted_affine_value
    (i : ActualE0PairIndex) (p : planeGrade K 3) (c : K) (hc : c ≠ 0)
    (h : originalCobleCubicDehomPullback K p =
      Polynomial.C c * originalCobleCubicOtherBranchProduct K i) :
    originalCobleCubicAtNode K i p.val ≠ 0 := by
  let x := a K (false,i)
  have hProd : (originalCobleCubicOtherBranchProduct K i).eval x ≠ 0 := by
    unfold originalCobleCubicOtherBranchProduct
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr (fun j hj => ?_)
    rw [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    exact sub_ne_zero.mpr (fun e => ((EPIPaperISexticProj.E0AlgebraicSpecialization.otherBranches_iff i j).mp hj)
      (congrArg Prod.snd (twenty_squares K (congrArg (fun z : K => z^2) e)).symm))
  have hn : (originalCobleCubicDehomPullback K p).eval x ≠ 0 := by
    rw [h,Polynomial.eval_mul,Polynomial.eval_C]
    exact mul_ne_zero hc hProd
  intro hz
  apply hn
  change (originalCobleCubicDehomPullback K p).eval (a K (false,i)) = 0
  rw [original_cubic_evaluate_same_original_branch K p (false,i),hz,mul_zero]

end EPIPaperISexticProj.E0AlgebraicSpecialization
