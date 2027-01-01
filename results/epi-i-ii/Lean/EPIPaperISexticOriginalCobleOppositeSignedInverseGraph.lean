import EPIPaperISexticOriginalCobleOppositeGraphRowQuotients
import EPIPaperISexticOriginalCobleOppositeSignedInversePolynomial

/-! Actual §13.2 opposite graph exponents are [u−2j]₊, even when
u itself is negative. The original signed numerical identity
h+2p−20u=6ϖ supplies the degree cutoff also in that case. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open Polynomial EPIPaperI.CobleWBranchSeries
open scoped BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a (i : ActualE0BranchIndex) := originalCobleEulerAllBranchParameter K i
private abbrev signedInverseNegPolynomial := (originalCobleEulerAllBranchPolynomial K).comp (-Polynomial.X)

theorem original_Coble_signed_opposite_graph_rows_factor_and_degree
    (h p w : ℕ) (u₀ : ℤ) (hNum : (h : ℤ)+2*(p : ℤ)-20*u₀=6*(w : ℤ))
    (G : WChartRing K) (hG : G.natDegree ≤ p)
    (hCoe : ∀ k, (G.coeff k).natDegree ≤ h)
    (hOpp : ∀ i : ActualE0BranchIndex, (branchParameter K)^u₀.toNat ∣ branchSeriesMap K (-a K i) G) :
    ∃ U : Fin (p+1) → K[X],
      (∀ j, originalCanonicalGraphRows K p G j = (signedInverseNegPolynomial K)^((u₀-2*(j.val : ℤ)).toNat)*U j) ∧
      (∀ j, (U j).natDegree ≤ min (6*w+38*j.val) (h+2*(p-j.val))) ∧
      G = ∑ j : Fin (p+1), Polynomial.C ((signedInverseNegPolynomial K)^((u₀-2*(j.val : ℤ)).toNat)*U j) *
        (Z K-(Y K)^2)^j.val := by
  by_cases hu : 0 ≤ u₀
  · have hN : h+2*p=6*w+20*u₀.toNat := by omega
    obtain ⟨U,hRows,hDeg,hSum⟩ := original_Coble_opposite_graph_rows_factor_and_degree
      K h p u₀.toNat w hN G hG hCoe hOpp
    have he (j : Fin (p+1)) : (u₀-2*(j.val : ℤ)).toNat = u₀.toNat-2*j.val := by omega
    refine ⟨U,?_,hDeg,?_⟩
    · intro j
      rw [he]
      exact hRows j
    · simpa only [he] using hSum
  · let U := originalCanonicalGraphRows K p G
    have he (j : Fin (p+1)) : (u₀-2*(j.val : ℤ)).toNat = 0 := by omega
    refine ⟨U,?_,?_,?_⟩
    · intro j
      rw [he,pow_zero,one_mul]
    · intro j
      have hD : (U j).natDegree ≤ h+2*(p-j.val) :=
        original_graph_canonical_row_degree_bound K h p G hG hCoe j
      have hj : j.val ≤ p := Nat.lt_succ_iff.mp j.isLt
      exact le_min (hD.trans (by omega)) hD
    · calc
        G = originalGraphExpandedPolynomial K p U := (original_graph_canonical_rows_reconstruct K p G hG).symm
        _ = _ := by
          unfold originalGraphExpandedPolynomial
          apply Finset.sum_congr rfl
          intro j _
          rw [he,pow_zero,one_mul]

theorem original_Coble_signed_inverse_opposite_graph_expansion
    (F : WChartRing K) (h q p t w : ℕ) (u₀ : ℤ)
    (ht : (t : ℤ)=2*(h : ℤ)-u₀) (hN : p+20*t=q+20*h)
    (hNum : (h : ℤ)+2*(p : ℤ)-20*u₀=6*(w : ℤ))
    (hF : F.natDegree ≤ q) (hCoe : ∀ k, (F.coeff k).natDegree ≤ h)
    (hOld : ∀ i : ActualE0BranchIndex, (branchParameter K)^t ∣ branchSeriesMap K (a K i) F) :
    ∃ (G : WChartRing K) (U : Fin (p+1) → K[X]),
      G.natDegree ≤ p ∧ (∀ k, (G.coeff k).natDegree ≤ h) ∧
      originalCobleWPolynomialBinaryForm K G h p =
        (originalCobleOppositeFractionTransform K h u₀).symm (originalCobleWPolynomialBinaryForm K F h q) ∧
      (∀ i : ActualE0BranchIndex, (branchParameter K)^u₀.toNat ∣ branchSeriesMap K (-a K i) G) ∧
      (∀ j, originalCanonicalGraphRows K p G j = (signedInverseNegPolynomial K)^((u₀-2*(j.val : ℤ)).toNat)*U j) ∧
      (∀ j, (U j).natDegree ≤ min (6*w+38*j.val) (h+2*(p-j.val))) ∧
      G = ∑ j : Fin (p+1), Polynomial.C ((signedInverseNegPolynomial K)^((u₀-2*(j.val : ℤ)).toNat)*U j)*
        (Z K-(Y K)^2)^j.val := by
  obtain ⟨G,hG,hGdeg,hForm,hOpp⟩ :=
    original_Coble_actual_signed_inverse_polynomial_with_opposite_weight K F h q p t u₀ ht hN hF hCoe hOld
  obtain ⟨U,hRows,hDegree,hSum⟩ :=
    original_Coble_signed_opposite_graph_rows_factor_and_degree K h p w u₀ hNum G hG hGdeg hOpp
  exact ⟨G,U,hG,hGdeg,hForm,hOpp,hRows,hDegree,hSum⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
