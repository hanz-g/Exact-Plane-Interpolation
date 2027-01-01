import EPIPaperISexticOriginalCobleOppositeCompletedConstructedArray

/-! Regular coefficients in the actual completed opposite eigenbasis
imply regular coefficients in the ordinary binary basis. Construct
the integral polynomial over the same K[[ζ]] and compare all
coefficients after its literal injection into the completion field. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPI.CobleOppositeRuling EPI.CobleFractionalOrderTransfer MvPolynomial
open scoped BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem original_completed_eigen_regular_implies_ordinary_coefficients
    (i : ActualE0BranchIndex) (h : ℕ) (F : BinaryForm (RatFunc K) h)
    (hReg : ∀ j : Fin (h+1), FractionalAtLeast (cobleCompletionInto K) PowerSeries.X 0
      (originalCompletedEigenArray K i h F j)) :
    ∀ m : Fin 2 →₀ ℕ, FractionalAtLeast (cobleCompletionInto K) PowerSeries.X 0
      (originalCobleOppositeCompletedRatMap K i (F.val.coeff m)) := by
  let e := cobleCompletionInto K
  let ψ := completedOppositeRoot K i
  have hR (j : Fin (h+1)) : ∃ r : PowerSeries K,
      originalCompletedEigenArray K i h F j = e r := by
    obtain ⟨r,hr⟩ := hReg j
    exact ⟨r,by simpa only [pow_zero,one_mul] using hr⟩
  choose r hr using hR
  let P : MvPolynomial (Fin 2) (PowerSeries K) :=
    ∑ j : Fin (h+1), C (r j) *
      (X 1-C ψ*X 0)^j.val * (X 1+C ψ*X 0)^(h-j.val)
  have hP : MvPolynomial.map e P =
      MvPolynomial.map (originalCobleOppositeCompletedRatMap K i) F.val := by
    rw [originalCompletedEigenArray_expand]
    unfold P
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change MvPolynomial.map e (C (r j) * (X 1-C ψ*X 0)^j.val *
        (X 1+C ψ*X 0)^(h-j.val)) =
      C (originalCompletedEigenArray K i h F j)*(X 1-C (e ψ)*X 0)^j.val*
        (X 1+C (e ψ)*X 0)^(h-j.val)
    simp only [map_mul,map_pow,map_sub,map_add,MvPolynomial.map_C,MvPolynomial.map_X,← hr j]
  intro m
  have hc := congrArg (fun Q : MvPolynomial (Fin 2) (CobleCompletedZFrac K) => Q.coeff m) hP
  rw [MvPolynomial.coeff_map,MvPolynomial.coeff_map] at hc
  exact ⟨P.coeff m,by simpa only [pow_zero,one_mul] using hc.symm⟩

theorem original_opposite_inverse_regular_ordinary_coefficients
    (i : ActualE0BranchIndex) (h t : ℕ) (u₀ : ℤ)
    (ht : (t : ℤ) = 2*(h : ℤ)-u₀)
    (F : BinaryForm (RatFunc K) h)
    (hReg : ∀ j : Fin (h+1), FractionalAtLeast (cobleCompletionInto K) PowerSeries.X
      ((t : ℤ)-2*(j.val : ℤ)).toNat
      (originalCompletedEigenCoefficient K i h u₀
        (originalCompletedEigenArray K i h ((originalCobleOppositeFractionTransform K h u₀).symm F) j) j)) :
    ∀ m : Fin 2 →₀ ℕ, FractionalAtLeast (cobleCompletionInto K) PowerSeries.X 0
      (originalCobleOppositeCompletedRatMap K i
        (((originalCobleOppositeFractionTransform K h u₀).symm F).val.coeff m)) := by
  let G := (originalCobleOppositeFractionTransform K h u₀).symm F
  have hW := (original_opposite_completed_coefficients_and_weight_exchange K i h t u₀ ht G).2.mp hReg
  apply original_completed_eigen_regular_implies_ordinary_coefficients K i h G
  intro j
  obtain ⟨r,hr⟩ := hW j
  refine ⟨PowerSeries.X^(u₀-2*((h : ℤ)-(j.val : ℤ))).toNat*r,?_⟩
  rw [pow_zero,one_mul,map_mul,map_pow]
  exact hr

end EPIPaperISexticProj.E0AlgebraicSpecialization
