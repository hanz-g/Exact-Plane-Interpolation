import EPIPaperISexticOriginalCobleCubicExactEighteenContacts

/-! For the same original chosen cubic there is no hidden finite zero
away from the other eighteen branches. In particular the finite axis
parameter 0 is not a zero. The point at infinity is a separate
homogeneous calculation, not an assumption here. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open scoped BigOperators
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem original_same_exact_cubic_nonzero_outside_its_other_eighteen
    (i : ActualE0PairIndex) (p : planeGrade K 3) (c y : K) (hc : c ≠ 0)
    (hp : originalCobleCubicDehomPullback K p = Polynomial.C c * originalCobleCubicOtherBranchProduct K i)
    (hy : ∀ b ∈ originalCobleCubicOtherBranches i, y ≠ originalCobleEulerAllBranchParameter K b) :
    (originalCobleCubicDehomPullback K p).eval y ≠ 0 := by
  rw [hp,Polynomial.eval_mul,Polynomial.eval_C]
  apply mul_ne_zero hc
  unfold originalCobleCubicOtherBranchProduct
  rw [Polynomial.eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro b hb
  rw [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  exact sub_ne_zero.mpr (hy b hb)

theorem original_same_exact_cubic_nonzero_at_the_finite_axis
    (i : ActualE0PairIndex) (p : planeGrade K 3) (c : K) (hc : c ≠ 0)
    (hp : originalCobleCubicDehomPullback K p = Polynomial.C c * originalCobleCubicOtherBranchProduct K i) :
    (originalCobleCubicDehomPullback K p).eval 0 ≠ 0 :=
  original_same_exact_cubic_nonzero_outside_its_other_eighteen K i p c 0 hc hp
    (fun b _ => (EPI.Roster.model.branch_nonzero (EPI.Roster.embed K) (EPI.Roster.embed_injective K) b).symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
