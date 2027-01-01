import EPIPaperISexticOriginalCobleCubicPairedBranchReadback
import Mathlib.Algebra.Polynomial.RingDivision

/-! Exact eighteen simple intersections of the actual cubic pulled back
to the original normalization. In particular it misses BOTH branches
over the selected omitted original node. No numerical sample is used. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open EPI.CobleOriginalBinaryDehomogeneousDegree
open scoped BigOperators Function
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev a := originalCobleEulerAllBranchParameter K

def originalCobleCubicOtherBranches (i : ActualE0PairIndex) : Finset ActualE0BranchIndex :=
  (Finset.univ : Finset Bool).product ((Finset.univ : Finset ActualE0PairIndex).erase i)

def originalCobleCubicOtherBranchProduct (i : ActualE0PairIndex) : Polynomial K :=
  ∏ j ∈ originalCobleCubicOtherBranches i, (Polynomial.X - Polynomial.C (a K j))

theorem otherBranches_iff (i : ActualE0PairIndex) (b : ActualE0BranchIndex) :
    b ∈ originalCobleCubicOtherBranches i ↔ b.2 ≠ i := by
  change b ∈ (Finset.univ : Finset Bool) ×ˢ ((Finset.univ : Finset ActualE0PairIndex).erase i) ↔ b.2 ≠ i
  exact Finset.mem_product.trans ⟨fun hb => (Finset.mem_erase.mp hb.2).1,
    fun hb => ⟨Finset.mem_univ b.1,Finset.mem_erase.mpr ⟨hb,Finset.mem_univ b.2⟩⟩⟩

private theorem branch_injective : Function.Injective (a K) := fun _ _ h =>
  twenty_squares K (congrArg (fun x : K => x^2) h)

private theorem otherProduct_degree (i : ActualE0PairIndex) :
    (originalCobleCubicOtherBranchProduct K i).natDegree = 18 := by
  change (∏ j ∈ originalCobleCubicOtherBranches i, (Polynomial.X - Polynomial.C (a K j))).natDegree = _
  rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
  change ((Finset.univ : Finset Bool) ×ˢ ((Finset.univ : Finset ActualE0PairIndex).erase i)).card = 18
  have h₀ : (Finset.univ : Finset Bool).card = 2 :=
    Finset.card_univ.trans Fintype.card_bool
  have h₁ : ((Finset.univ : Finset ActualE0PairIndex).erase i).card = 9 :=
    (Finset.card_erase_of_mem (Finset.mem_univ i)).trans (by decide)
  exact (Finset.card_product (Finset.univ : Finset Bool)
    ((Finset.univ : Finset ActualE0PairIndex).erase i)).trans (congrArg₂ (·*·) h₀ h₁)

private theorem otherProduct_nonzero (i : ActualE0PairIndex) :
    originalCobleCubicOtherBranchProduct K i ≠ 0 := by
  change (∏ j ∈ originalCobleCubicOtherBranches i, (Polynomial.X - Polynomial.C (a K j))) ≠ 0
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => Polynomial.X_sub_C_ne_zero (a K j))

theorem original_cubic_pulls_back_to_exact_other_eighteen_linear_factors
    (i : ActualE0PairIndex) :
    ∃ (p : planeGrade K 3) (c : K), c ≠ 0 ∧
      originalCobleCubicDehomPullback K p =
        Polynomial.C c * originalCobleCubicOtherBranchProduct K i := by
  obtain ⟨p,hp,hNodes⟩ := original_nonzero_cubic_through_other_nine_nodes K i
  let f := originalCobleCubicDehomPullback K p
  let D := originalCobleCubicOtherBranchProduct K i
  let S := originalCobleCubicOtherBranches i
  let P := fun j : ActualE0BranchIndex => Polynomial.X - Polynomial.C (a K j)
  have hf (j : ActualE0BranchIndex) (hj : j ∈ S) : P j ∣ f := by
    apply Polynomial.dvd_iff_isRoot.mpr
    change f.eval (a K j) = 0
    rw [original_cubic_evaluate_same_original_branch K p j, hNodes _ ((otherBranches_iff i j).mp hj),mul_zero]
  have hDvd : D ∣ f :=
    Finset.prod_dvd_of_coprime
      ((Polynomial.pairwise_coprime_X_sub_C (branch_injective K)).set_pairwise (S : Set ActualE0BranchIndex)) hf
  have hs : (literalSexticSubstitution K p.val).IsHomogeneous 18 :=
    literalSexticSubstitution_homogeneous K 3 p.val p.property
  have hn : f ≠ 0 :=
    dehom_nonzero K _ hs (literal_nonzero_cubic_restriction_ne_zero K p hp)
  have h18 : f.natDegree ≤ 18 := dehom_natDegree_le K _ hs
  obtain ⟨r,hr⟩ := hDvd
  have hrn : r ≠ 0 := fun e => hn (hr.trans (by rw [e,mul_zero]))
  have hrdeg : r.natDegree = 0 := by
    rw [hr,Polynomial.natDegree_mul (otherProduct_nonzero K i) hrn,otherProduct_degree] at h18
    omega
  let c := r.coeff 0
  have hrc : r = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hrdeg
  have hc : c ≠ 0 := fun e => hrn (hrc.trans (by rw [e,map_zero]))
  refine ⟨p,c,hc,?_⟩
  exact hr.trans ((congrArg (fun z : Polynomial K => D*z) hrc).trans (mul_comm D _))

theorem original_exact_cubic_misses_omitted_node_and_is_simple_on_other_branches
    (i : ActualE0PairIndex) :
    ∃ p : planeGrade K 3,
      (∀ b : ActualE0BranchIndex, b.2 = i → (originalCobleCubicDehomPullback K p).eval (a K b) ≠ 0) ∧
      (∀ b : ActualE0BranchIndex, b.2 ≠ i →
        (originalCobleCubicDehomPullback K p).eval (a K b) = 0 ∧
        (originalCobleCubicDehomPullback K p).derivative.eval (a K b) ≠ 0) := by
  classical
  obtain ⟨p,c,hc,hp⟩ := original_cubic_pulls_back_to_exact_other_eighteen_linear_factors K i
  let S := originalCobleCubicOtherBranches i
  let P := fun j : ActualE0BranchIndex => Polynomial.X - Polynomial.C (a K j)
  have hn (b j : ActualE0BranchIndex) (h : j ≠ b) : (P j).eval (a K b) ≠ 0 := by
    change (Polynomial.X - Polynomial.C (a K j)).eval (a K b) ≠ 0
    rw [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    exact sub_ne_zero.mpr (fun hz => h ((branch_injective K hz).symm))
  refine ⟨p,fun b hb => ?_,fun b hb => ?_⟩
  · rw [hp,Polynomial.eval_mul,Polynomial.eval_C]
    apply mul_ne_zero hc
    change (∏ j ∈ S, P j).eval (a K b) ≠ 0
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun j hj =>
      hn b j (fun h => ((otherBranches_iff i j).mp hj) (h.symm ▸ hb)))
  · have bS : b ∈ S := (otherBranches_iff i b).mpr hb
    let D := ∏ j ∈ S.erase b, P j
    have hD : originalCobleCubicOtherBranchProduct K i = P b * D :=
      (Finset.mul_prod_erase S P bS).symm
    have hDval : D.eval (a K b) ≠ 0 := by
      change (∏ j ∈ S.erase b, P j).eval (a K b) ≠ 0
      rw [Polynomial.eval_prod]
      exact Finset.prod_ne_zero_iff.mpr (fun j hj => hn b j (Finset.ne_of_mem_erase hj))
    have hzero : (P b).eval (a K b) = 0 := by simp only [P,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_self]
    have hderiv : (P b).derivative = 1 := Polynomial.derivative_X_sub_C _
    constructor
    · rw [hp,hD,Polynomial.eval_mul,Polynomial.eval_mul,hzero,zero_mul,mul_zero]
    · rw [hp,hD,Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add,
        Polynomial.derivative_mul,hderiv,one_mul,Polynomial.eval_mul,Polynomial.eval_C,
        Polynomial.eval_add,Polynomial.eval_mul,hzero,zero_mul,add_zero]
      exact mul_ne_zero hc hDval

end EPIPaperISexticProj.E0AlgebraicSpecialization
