import EPIPaperISexticOriginalCobleCubicExactEighteenContacts

/-! The genuine original homogeneous binary restriction is determined
by its degree-18 dehomogenization. Hence the same cubic has the exact
other-nine-pair divisor also at the projective ends; infinity is not
an unexamined extra point. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj EPI.CobleOriginalBinaryDehomogeneousDegree
open scoped BigOperators
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev a := originalCobleEulerAllBranchParameter K

def originalCobleCubicBinaryOtherPairFactors (i : ActualE0PairIndex) : Poly K :=
  ∏ j ∈ originalCobleCubicOtherBranches i, (coordX K - MvPolynomial.C (a K j)*coordZ K)

private theorem other_card (i : ActualE0PairIndex) : (originalCobleCubicOtherBranches i).card = 18 := by
  change ((Finset.univ : Finset Bool) ×ˢ ((Finset.univ : Finset ActualE0PairIndex).erase i)).card = 18
  have h₀ : (Finset.univ : Finset Bool).card = 2 := Finset.card_univ.trans Fintype.card_bool
  have h₁ : ((Finset.univ : Finset ActualE0PairIndex).erase i).card = 9 :=
    (Finset.card_erase_of_mem (Finset.mem_univ i)).trans (by decide)
  exact (Finset.card_product (Finset.univ : Finset Bool)
    ((Finset.univ : Finset ActualE0PairIndex).erase i)).trans (congrArg₂ (·*·) h₀ h₁)

private theorem homogeneousOtherPairFactors (i : ActualE0PairIndex) :
    (originalCobleCubicBinaryOtherPairFactors K i).IsHomogeneous 18 := by
  let S := originalCobleCubicOtherBranches i
  let f := fun j : ActualE0BranchIndex => coordX K - MvPolynomial.C (a K j)*coordZ K
  have hF (j : ActualE0BranchIndex) : (f j).IsHomogeneous 1 :=
    (show (coordX K).IsHomogeneous 1 from MvPolynomial.isHomogeneous_X K (0 : Fin 2)).sub
      ((MvPolynomial.isHomogeneous_C (Fin 2) (a K j)).mul
        (show (coordZ K).IsHomogeneous 1 from coordZ_grade K))
  change (∏ j ∈ S, f j).IsHomogeneous 18
  have h := MvPolynomial.IsHomogeneous.prod (s := S) (φ := f) (n := fun _ => 1) (fun j _ => hF j)
  have hn : (∑ _ ∈ S, (1 : ℕ)) = 18 := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_one]
    exact other_card i
  exact hn ▸ h

private theorem dehom_other_pair_factors (i : ActualE0PairIndex) :
    dehom K (originalCobleCubicBinaryOtherPairFactors K i) = originalCobleCubicOtherBranchProduct K i := by
  unfold originalCobleCubicBinaryOtherPairFactors originalCobleCubicOtherBranchProduct
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j _
  have hC : dehom K (MvPolynomial.C (a K j)) = Polynomial.C (a K j) := MvPolynomial.eval₂Hom_C _ _ _
  have hx : dehom K (coordX K) = Polynomial.X := param_X _ _
  have hz : dehom K (coordZ K) = 1 := param_Z _ _
  rw [map_sub,map_mul,hx,hz,hC,mul_one]

theorem original_same_cubic_homogeneous_binary_factorization
    (i : ActualE0PairIndex) (p : planeGrade K 3) (c : K)
    (h : originalCobleCubicDehomPullback K p =
      Polynomial.C c * originalCobleCubicOtherBranchProduct K i) :
    literalSexticSubstitution K p.val =
      MvPolynomial.C c * originalCobleCubicBinaryOtherPairFactors K i := by
  let s := literalSexticSubstitution K p.val
  let q := MvPolynomial.C c * originalCobleCubicBinaryOtherPairFactors K i
  have hs : s.IsHomogeneous 18 := literalSexticSubstitution_homogeneous K 3 p.val p.property
  have hq : q.IsHomogeneous 18 :=
    (MvPolynomial.isHomogeneous_C (Fin 2) c).mul (homogeneousOtherPairFactors K i)
  have hC : dehom K (MvPolynomial.C c) = Polynomial.C c := MvPolynomial.eval₂Hom_C _ _ _
  have hQ : dehom K q = Polynomial.C c * originalCobleCubicOtherBranchProduct K i := by
    unfold q
    rw [map_mul,hC,dehom_other_pair_factors]
  apply sub_eq_zero.mp
  by_contra hn
  apply dehom_nonzero K (s-q) (hs.sub hq) hn
  rw [map_sub,show dehom K s = dehom K q from h.trans hQ.symm,sub_self]

theorem original_same_cubic_nonzero_on_actual_binary_infinity
    (i : ActualE0PairIndex) (p : planeGrade K 3) (c : K)
    (h : originalCobleCubicDehomPullback K p =
      Polynomial.C c * originalCobleCubicOtherBranchProduct K i) :
    (literalSexticSubstitution K p.val).eval (fun j : Fin 2 => if j=0 then 1 else 0) = c := by
  let z := fun j : Fin 2 => if j=0 then (1 : K) else 0
  let e : Poly K →+* K := MvPolynomial.eval z
  have hX : e (coordX K) = 1 :=
    (show e (coordX K) = z 0 from MvPolynomial.eval_X (f := z) (0 : Fin 2)).trans (ite_eq_left rfl)
  have hZ : e (coordZ K) = 0 :=
    (show e (coordZ K) = z 1 from MvPolynomial.eval_X (f := z) (1 : Fin 2)).trans
      (ite_eq_right (by decide : (1 : Fin 2) ≠ 0))
  have hL (j : ActualE0BranchIndex) :
      e (coordX K - MvPolynomial.C (a K j)*coordZ K) = 1 := by
    rw [map_sub,map_mul,hX,hZ,mul_zero,sub_zero]
  change e (literalSexticSubstitution K p.val) = c
  rw [original_same_cubic_homogeneous_binary_factorization K i p c h,map_mul,
    show e (MvPolynomial.C c) = c from MvPolynomial.eval_C c]
  have hPart : e (originalCobleCubicBinaryOtherPairFactors K i) = 1 := by
    unfold originalCobleCubicBinaryOtherPairFactors
    simp only [map_prod,hL,Finset.prod_const_one]
  exact (congrArg (fun v : K => c*v) hPart).trans (mul_one c)

end EPIPaperISexticProj.E0AlgebraicSpecialization
