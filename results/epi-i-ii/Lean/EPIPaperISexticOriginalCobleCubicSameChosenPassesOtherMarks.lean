import EPIPaperISexticOriginalCobleCubicExactEighteenContacts

/-! The same cubic whose exact binary pullback is specified, not a
second existential choice, passes through all other original marked
plane nodes. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open scoped BigOperators
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem original_same_exact_cubic_passes_each_other_mark
    (i j : ActualE0PairIndex) (p : planeGrade K 3) (c : K) (hij : j ≠ i)
    (hp : originalCobleCubicDehomPullback K p =
      Polynomial.C c * originalCobleCubicOtherBranchProduct K i) :
    originalCobleCubicAtNode K j p.val = 0 := by
  let b : ActualE0BranchIndex := (false,j)
  let x := originalCobleEulerAllBranchParameter K b
  let S := originalCobleCubicOtherBranches i
  have hb : b ∈ S := by
    change b ∈ (Finset.univ : Finset Bool) ×ˢ ((Finset.univ : Finset ActualE0PairIndex).erase i)
    exact Finset.mem_product.mpr ⟨Finset.mem_univ b.1,Finset.mem_erase.mpr ⟨hij,Finset.mem_univ b.2⟩⟩
  have hzero : (originalCobleCubicOtherBranchProduct K i).eval x = 0 := by
    change (∏ k ∈ S, (Polynomial.X-Polynomial.C (originalCobleEulerAllBranchParameter K k))).eval x = 0
    rw [Polynomial.eval_prod]
    apply Finset.prod_eq_zero hb
    rw [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    exact sub_self x
  have hev : (originalCobleCubicDehomPullback K p).eval x = 0 := by
    rw [hp,Polynomial.eval_mul,hzero,mul_zero]
  have hread := original_cubic_evaluate_same_original_branch K p b
  change (originalCobleCubicDehomPullback K p).eval x = x^6 * originalCobleCubicAtNode K j p.val at hread
  have hn : x ≠ 0 := EPI.Roster.model.branch_nonzero (EPI.Roster.embed K) (EPI.Roster.embed_injective K) b
  exact (mul_eq_zero.mp (hread.symm.trans hev)).resolve_left (pow_ne_zero _ hn)

end EPIPaperISexticProj.E0AlgebraicSpecialization
