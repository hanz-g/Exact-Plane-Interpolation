import EPIPaperISexticOriginalCobleCubicHomogeneousRestriction
import EPIPaperISexticOriginalCobleOriginalGammaCoframeAxisCover

/-! The same original homogeneous cubic substitution is nonvanishing
on the actual P20 puncture of the true normalization, including
both original axes. This is a statement on all scheme points. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem original_coble_same_cubic_binary_nonvanishing_on_P20
    (i : ActualE0PairIndex) (p : planeGrade K 3) (c : K) (hc : c ≠ 0)
    (hp : originalCobleCubicDehomPullback K p =
      Polynomial.C c * originalCobleCubicOtherBranchProduct K i) :
    Proj.basicOpen (grade K) (originalCobleGammaBranchPolynomialHomogeneous K) ≤
      Proj.basicOpen (grade K) (literalSexticSubstitution K p.val) := by
  classical
  let S := originalCobleCubicOtherBranches i
  let f := fun j : ActualE0BranchIndex =>
    coordX K - MvPolynomial.C (originalCobleEulerAllBranchParameter K j)*coordZ K
  let H := ∏ j ∈ Finset.univ \ S, f j
  have hProd : H * originalCobleCubicBinaryOtherPairFactors K i =
      originalCobleGammaBranchPolynomialHomogeneous K := by
    change (∏ j ∈ Finset.univ \ S, f j) * (∏ j ∈ S, f j) = ∏ j, f j
    exact Finset.prod_sdiff (Finset.subset_univ S)
  intro x hx
  let P : Ideal (Poly K) := x.asHomogeneousIdeal.toIdeal
  have hP : P.IsPrime := x.isPrime
  change originalCobleGammaBranchPolynomialHomogeneous K ∉ P at hx
  change literalSexticSubstitution K p.val ∉ P
  rw [original_same_cubic_homogeneous_binary_factorization K i p c hp]
  intro hZero
  have hUnit : IsUnit (MvPolynomial.C c : Poly K) :=
    (isUnit_iff_ne_zero.mpr hc).map (MvPolynomial.C : K →+* Poly K)
  have hC : (MvPolynomial.C c : Poly K) ∉ P :=
    fun h => hP.ne_top (Ideal.eq_top_of_isUnit_mem P h hUnit)
  exact hx (hProd ▸ P.mul_mem_left H ((hP.mem_or_mem hZero).resolve_left hC))

end EPIPaperISexticProj.E0AlgebraicSpecialization
