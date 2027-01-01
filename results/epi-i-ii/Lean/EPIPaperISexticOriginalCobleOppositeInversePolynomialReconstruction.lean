import EPIPaperISexticOriginalCobleOppositeAdjugatePolynomialNumerator
import EPIPaperISexticOriginalCobleOppositeGlobalPolynomialRegularity
import EPIPaperISexticOriginalCobleWPolynomialBinaryForm
import EPICobleBinaryDehomogeneousCoefficient
import EPICobleBivariatePolynomialFromBaseCoefficients

/-! Actual inverse (13.5): all ordinary coefficients are polynomials
of degree at most p after regularity at all TWENTY true determinant
fibres. Reconstruct a bivariate polynomial with the same inverse
homogeneous binary form, not merely some coefficients in K(z). -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPI.CobleOppositeRuling EPI.CobleFractionalOrderTransfer
open EPI.CobleBivariatePolynomialCoefficientTable EPIPaperI.CobleWBranchSeries
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev L := RatFunc K
private abbrev into := algebraMap (Polynomial K) (L K)
private abbrev T (h : ℕ) (u₀ : ℤ) := originalCobleOppositeFractionTransform K h u₀
private abbrev E := originalOppositeBinaryDehom K

theorem original_Coble_inverse_actual_binary_coefficient_is_bounded_polynomial
    (h q p t : ℕ) (u₀ : ℤ) (ht : (t : ℤ) = 2*(h : ℤ)-u₀)
    (hN : p+20*t = q+20*h)
    (F : BinaryForm (L K) h) (a : Fin (h+1) → K[X])
    (ha : ∀ j, F.val.coeff (binaryCoeffExponent h j) = into K (a j))
    (haDeg : ∀ j, (a j).natDegree ≤ q)
    (j : Fin (h+1))
    (hReg : ∀ i : ActualE0BranchIndex,
      FractionalAtLeast (cobleCompletionInto K) PowerSeries.X 0
        (originalCobleOppositeCompletedRatMap K i
          (((T K h u₀).symm F).val.coeff (binaryCoeffExponent h j)))) :
    ∃ g : Polynomial K,
      ((T K h u₀).symm F).val.coeff (binaryCoeffExponent h j) = into K g ∧
      g.natDegree ≤ p := by
  let G := (T K h u₀).symm F
  let N := originalOppositeAdjugateNumerator K h a
  let b := G.val.coeff (binaryCoeffExponent h j)
  have hb : (E K G.val).coeff (h-j.val) = b := binary_dehom_coeff_exact h G j
  have hNum := original_opposite_inverse_dehom_coeff_has_polynomial_numerator
    K h t u₀ ht F a ha (h-j.val)
  change into K (N.coeff (h-j.val)) = (originalCobleOppositeP2Fraction K)^t*(E K G.val).coeff (h-j.val) at hNum
  rw [hb] at hNum
  obtain ⟨g,hg,hEq⟩ := original_coble_opposite_P2_denominator_cleared_of_twenty_completed_regularity
    K t (N.coeff (h-j.val)) b hNum hReg
  refine ⟨g,hg,?_⟩
  by_cases hg0 : g = 0
  · rw [hg0,Polynomial.natDegree_zero]
    exact Nat.zero_le _
  have hBound : (N.coeff (h-j.val)).natDegree ≤ q+20*h :=
    original_opposite_adjugate_numerator_degree K h q a haDeg (h-j.val)
  rw [hEq,Polynomial.natDegree_mul
    (pow_ne_zero _ (originalCobleOppositeP2_ne_zero K)) hg0,
    Polynomial.natDegree_pow,original_Coble_P2_natDegree K] at hBound
  omega

theorem original_Coble_inverse_actual_binary_form_reconstructs_polynomial
    (h q p t : ℕ) (u₀ : ℤ) (ht : (t : ℤ) = 2*(h : ℤ)-u₀)
    (hN : p+20*t = q+20*h)
    (F : BinaryForm (L K) h) (a : Fin (h+1) → K[X])
    (ha : ∀ j, F.val.coeff (binaryCoeffExponent h j) = into K (a j))
    (haDeg : ∀ j, (a j).natDegree ≤ q)
    (hReg : ∀ (j : Fin (h+1)) (i : ActualE0BranchIndex),
      FractionalAtLeast (cobleCompletionInto K) PowerSeries.X 0
        (originalCobleOppositeCompletedRatMap K i
          (((T K h u₀).symm F).val.coeff (binaryCoeffExponent h j)))) :
    ∃ G : WChartRing K, G.natDegree ≤ p ∧ (∀ k, (G.coeff k).natDegree ≤ h) ∧
      originalCobleWPolynomialBinaryForm K G h p = (T K h u₀).symm F := by
  let H := (T K h u₀).symm F
  have hA (j : Fin (h+1)) : ∃ g : Polynomial K,
      H.val.coeff (binaryCoeffExponent h j) = into K g ∧ g.natDegree ≤ p :=
    original_Coble_inverse_actual_binary_coefficient_is_bounded_polynomial
      K h q p t u₀ ht hN F a ha haDeg j (hReg j)
  let b : Fin (h+1) → Polynomial K := fun j => (hA j).choose
  have hb (j : Fin (h+1)) : H.val.coeff (binaryCoeffExponent h j) = into K (b j) ∧
      (b j).natDegree ≤ p := (hA j).choose_spec
  let G := bivariateFromBase K h p b
  refine ⟨G,bivariateFromBase_natDegree_le K h p b,
    bivariateFromBase_inner_degree_le K h p b,?_⟩
  apply binaryForm_eq_of_all_array_coefficients
  intro j
  rw [original_Coble_W_binary_form_exact_base_coefficients,
    bivariateFromBase_exact_coefficient K h p b (fun j => (hb j).2) j]
  exact (hb j).1.symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
